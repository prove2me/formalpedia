-- Prove2me | solution 1 for GlobalTheory.HL.RatPat.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:41:30.451778+00:00
-- url     : https://prove2.me/submissions/a9cec593-9924-4aee-a8f8-9fb2a4893a67

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_dc.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserRationalUnitriangularPairsStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_71.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockUnitriangularRationalFromCommonStabiliser
import Theorems.hex_b2.hex_63.Thm_GlobalTheory_HL_RatPat_pt_shape
import Theorems.hex_30.hex_c2.Thm_GlobalTheory_HL_RatPat_det_ne_zero_of_monomial
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_HL_RatPat_exists_upper
import Theorems.hex_f5.hex_d6.Thm_GlobalTheory_HL_RatPat_hf_smul
import Theorems.hex_bc.hex_b2.Thm_GlobalTheory_HL_RatPat_nonempty_places
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e9.hex_59.Thm_GlobalTheory_HL_RatExt_rational_extend
import Theorems.hex_e1.hex_b9.Thm_GlobalTheory_T_hermitianStabiliser_rational_unitriangular_pairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.RatPat
namespace GlobalTheory.HL.RatPat
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
    (A : Places F E sig), ∀ (r k : ℕ) (G : GFrames A r k), ∀ t : Matrix (Fin (r + 1)) (Fin (r + 1)) E,
    (∀ i j, ¬ (i < j ∧ ∀ l : Fin (r + 2), ((i : Fin (r + 1)) : ℕ) < l → (l : ℕ) ≤ ((j : Fin (r + 1)) : ℕ) →
      G.D l = 0) → t i j = if i = j then 1 else 0) →
    ∃ g ∈ G.St, ∀ j, g (G.f j) = ∑ i, t i j • G.f i := by
  intro F E _ _ _ _ _ sig A r k G t ht
  obtain ⟨p⟩ := nonempty_places F
  haveI : Nontrivial (A.loc p).Ep :=
    Module.nontrivial_of_finrank_pos (R := (A.loc p).Fp) (by rw [(A.loc p).rank]; norm_num)
  have hinj : Function.Injective (A.loc p).ιE := (A.loc p).ιE.injective

  have hZ : ∀ a b, (A.loc p).ιE (G.Zh a b) =
      algebraMap (A.loc p).Fp (A.loc p).Ep (((G.c p : (A.loc p).Fp)) ^ (r - (b : ℕ))) *
      algebraMap (A.loc p).Fp (A.loc p).Ep (((G.c p : (A.loc p).Fp)) ^ (r - (a : ℕ))) *
      ((G.S p).w.mat a b * (-1) ^ (r - (b : ℕ))) := by
    intro a b
    have hform := (GlobalTheory.HL.RatExt.rational_extend A (k + 2 * r + 1) p).2.2.2.2.1 G.Hm (G.f' b) (G.f a)
    have e1 : G.Zh a b = ∑ i, ∑ j, G.f' b i * G.Hm i j * sig (G.f a j) := rfl
    rw [e1, ← hform, ← G.Hm_eq p, ← G.f_eq p a, ← G.f'_eq p b, hf_smul, ← (G.S p).relevant]
  have hne : ∀ a b, G.Zh a b ≠ 0 ↔ (G.S p).w.mat a b ≠ 0 := by
    intro a b
    have hu : IsUnit (algebraMap (A.loc p).Fp (A.loc p).Ep (((G.c p : (A.loc p).Fp)) ^ (r - (b : ℕ))) *
        algebraMap (A.loc p).Fp (A.loc p).Ep (((G.c p : (A.loc p).Fp)) ^ (r - (a : ℕ)))) :=
      (((G.c p).isUnit.pow _).map _).mul (((G.c p).isUnit.pow _).map _)
    have hs : IsUnit ((-1 : (A.loc p).Ep) ^ (r - (b : ℕ))) := (isUnit_one.neg).pow _
    rw [ne_eq, ne_eq, ← map_eq_zero_iff _ hinj, hZ, hu.mul_right_eq_zero, hs.mul_left_eq_zero]
  obtain ⟨ρ, hρ, hρw, hρB⟩ := pt_shape (G.S p).w
  have hZρ : ∀ a b, G.Zh a b ≠ 0 ↔ b = ρ a := fun a b => (hne a b).trans (hρw a b)

  have hD : ∀ l : Fin (r + 2), (∀ a : Fin (r + 1), (a : ℕ) < l → ((ρ a : Fin (r + 1)) : ℕ) < l) → G.D l ≠ 0 := by
    intro l hl
    let e : Fin l → Fin (r + 1) := Fin.castLE (Nat.lt_succ_iff.mp l.2)
    let σ' : Fin l → Fin l := fun i => ⟨ρ (e i), hl (e i) i.2⟩
    have he : ∀ i, ρ (e (σ' i)) = e i := fun i => by
      show ρ (ρ (e i)) = e i
      exact hρ _
    have hσ : Function.Involutive σ' := fun i => Fin.ext (by
      show ((ρ (e (σ' i)) : Fin (r + 1)) : ℕ) = i
      rw [he]; rfl)
    refine det_ne_zero_of_monomial _ hσ.toPerm fun a b => ?_
    show G.Zh (e a) (e b) ≠ 0 ↔ b = σ' a
    rw [hZρ]
    constructor
    · intro h; exact Fin.ext (by rw [show (b : ℕ) = (e b : ℕ) from rfl, h])
    · intro h; subst h; rfl
  obtain ⟨s', hs'up, hs'⟩ := exists_upper G.Zh (t.map sig).transpose ρ
    (fun x y => ∀ l : Fin (r + 2), (x : ℕ) < l → (l : ℕ) ≤ (y : ℕ) → G.D l = 0) hρ hZρ
    (fun x y hxy hB => hρB x y hxy fun l h1 h2 hcl =>
      hD ⟨l, by have := y.2; omega⟩ hcl (hB ⟨l, by have := y.2; omega⟩ h1 h2))
    (fun a => by simp [ht a a (fun h => lt_irrefl _ h.1)])
    (fun a b hab hB => by
      simp only [Matrix.transpose_apply, Matrix.map_apply]
      rw [ht b a hB, if_neg (Ne.symm hab), map_zero])
  have htup : (∀ i j, j < i → t i j = 0) ∧ ∀ i, t i i = 1 :=
    ⟨fun i j hij => by rw [ht i j (fun h => lt_asymm h.1 hij), if_neg (ne_of_gt hij)],
      fun i => by rw [ht i i (fun h => lt_irrefl _ h.1), if_pos rfl]⟩
  obtain ⟨h, hh, hf1, -⟩ := (GlobalTheory.T.hermitianStabiliser_rational_unitriangular_pairs A r k G t s' htup hs'up).1 hs'
  exact ⟨h, hh, hf1⟩
end GlobalTheory.HL.RatPat
