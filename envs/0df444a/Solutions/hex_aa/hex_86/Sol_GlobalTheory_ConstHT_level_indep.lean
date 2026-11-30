-- Prove2me | solution 1 for GlobalTheory.ConstHT.level_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:11:27.858585+00:00
-- url     : https://prove2.me/submissions/9f59af8f-bce8-42c4-8ad2-4a8fce16af3b

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantPDivGroupOmegaTrivialHodgeTateBasis
import Theorems.hex_19.hex_c0.Thm_GlobalTheory_ConstHT_exists_eq_apply_of_algHom
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_b0.hex_74.Thm_GlobalTheory_PDivGroup_TateOver_conv_eq_one_iff
import Theorems.hex_d3.hex_c3.Thm_GlobalTheory_PDivGroup_hodgeTate_val
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_33.hex_37.Thm_GlobalTheory_PDivGroup_pt_surjective
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstHT
open GlobalTheory.PDivLat
namespace GlobalTheory.ConstHT
theorem _root_.solution (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (O : Type) [CommRing O] [IsDomain O] [Algebra O C] [IsIntegrallyClosedIn O C]
    (G : PDivGroup p O) (hG : IsConst G) (h : ℕ) (b : Module.Basis (Fin h) ℤ_[p] G.Tate) (n : ℕ)
    (c : Fin h → O) (hc : ∑ i, c i • (hodgeTate G (b i)).1 n = 0) (i : Fin h) :
    (p : O) ^ n ∣ c i := by
  obtain ⟨e⟩ := hG n
  let β : Module.Basis (Fin (p ^ (n * G.height))) O (G.A n) :=
    (Pi.basisFun O (Fin (p ^ (n * G.height)))).map e.symm.toLinearEquiv
  let γ : Fin (p ^ (n * G.height)) → (G.A n →ₐ[O] O) := fun k =>
    (Pi.evalAlgHom O (fun _ => O) k).comp (e : G.A n →ₐ[O] _)
  have hγ : ∀ k, β.coord k = (γ k).toLinearMap := fun k => LinearMap.ext fun x => by
    simp [β, γ]
  let B : Module.Basis (Fin (p ^ (n * G.height))) O (CartierDual O (G.A n)) :=
    β.dualBasis.map (CartierDual.toDual O (G.A n)).symm
  have hB : ∀ k, B k = toConv (γ k).toLinearMap := fun k => by
    simp only [B, Module.Basis.map_apply, Module.Basis.coe_dualBasis, hγ]
    rfl
  have hall : ∀ x : G.A n →ₐ[O] O, ∃ k, x = γ k := fun x => by
    obtain ⟨k, hk⟩ := exists_eq_apply_of_algHom (x.comp e.symm.toAlgHom)
    exact ⟨k, AlgHom.ext fun a => by simpa [γ] using hk (e a)⟩
  let Q := O ⧸ Ideal.span {(p : O) ^ n}
  let g : ZMod (p ^ n) →+ Q := ZMod.lift (p ^ n) ⟨Int.castAddHom Q, by
    change (((p ^ n : ℕ) : ℤ) : Q) = 0
    rw [Int.cast_natCast, Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩
  have hg1 : g 1 = 1 := by
    rw [← Int.cast_one, ZMod.lift_coe]
    simp
  let f : G.Tate →+ Q :=
    g.comp ((PadicInt.toZModPow n).toAddMonoidHom.comp (b.coord i).toAddMonoidHom)
  have hz : ((p : ZMod (p ^ n)) ^ n) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hf0 : ∀ u : G.Tate, f ((p : ℤ_[p]) ^ n • u) = 0 := fun u => by
    simp only [f, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, smul_eq_mul, map_mul, map_pow,
      map_natCast]
    rw [hz, zero_mul, map_zero]
  have hf : ∀ t s : G.Tate, t.pt n = s.pt n → f t = f s := fun t s hts => by
    have h1 : tateLevel G n (t - s) = 0 := by
      rw [map_sub, sub_eq_zero, tateLevel_apply, tateLevel_apply]
      simp only [TateOver.conv, hts]
    obtain ⟨u, hu⟩ := (TateOver.conv_eq_one_iff (t - s) n).1 (by simpa using h1)
    rw [← sub_eq_zero, ← map_sub, ← hu, hf0]
  let a : (G.A n →ₐ[O] O) → Q := fun x => f (Classical.choose (G.pt_surjective C n x))
  have ha : ∀ t : G.Tate, a (t.pt n) = f t := fun t =>
    hf _ _ (Classical.choose_spec (G.pt_surjective C n (t.pt n)))
  let D : CartierDual O (G.A n) →ₗ[O] Q := B.constr O (fun k => a (γ k))
  have hDpt : ∀ x : G.A n →ₐ[O] O, D (toConv x.toLinearMap) = a x := fun x => by
    obtain ⟨k, rfl⟩ := hall x
    rw [← hB, Module.Basis.constr_basis]
  have hε : ∀ x : G.A n →ₐ[O] O,
      counitAlgHom O (CartierDual O (G.A n)) (toConv x.toLinearMap) = 1 := fun x => by
    rw [Bialgebra.counitAlgHom_apply, CartierDual.counit_apply]
    exact map_one x
  have hmul : ∀ x y : G.A n →ₐ[O] O, a (toConv x * toConv y).ofConv = a x + a y := fun x y => by
    obtain ⟨t, rfl⟩ := G.pt_surjective C n x
    obtain ⟨s, rfl⟩ := G.pt_surjective C n y
    change a ((t + s).pt n) = _
    rw [ha, ha, ha, map_add]
  let M : CartierDual O (G.A n) →ₗ[O] CartierDual O (G.A n) →ₗ[O] Q :=
    (LinearMap.lsmul O Q).compl₁₂ (counitAlgHom O (CartierDual O (G.A n))).toLinearMap D
  have key : (LinearMap.mul O (CartierDual O (G.A n))).compr₂ D = M + M.flip :=
    B.ext fun k => B.ext fun l => by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.add_apply,
        LinearMap.flip_apply, M, LinearMap.compl₁₂_apply, LinearMap.lsmul_apply,
        AlgHom.toLinearMap_apply, hB, hε, one_smul]
      rw [← AlgHom.toLinearMap_convMul, hDpt, hDpt, hDpt, hmul, add_comm]
  have hD : ∀ u v, D (u * v) = counitAlgHom O (CartierDual O (G.A n)) u • D v +
      counitAlgHom O (CartierDual O (G.A n)) v • D u := fun u v =>
    LinearMap.congr_fun₂ key u v
  let Dl := AugCot.lift (counitAlgHom O (CartierDual O (G.A n))) D hD
  have hDl : ∀ i', Dl ((hodgeTate G (b i')).1 n) = if i' = i then 1 else 0 := fun i' => by
    rw [hodgeTate_val]
    change Dl (AugCot.d _ _) = _
    rw [AugCot.lift_d, hDpt, ha]
    simp only [f, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
      Module.Basis.repr_self, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
    by_cases hi : i' = i
    · subst hi; rw [Finsupp.single_eq_same, map_one, hg1, if_pos rfl]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hi), map_zero, map_zero, if_neg hi]
  have h2 := congrArg Dl hc
  rw [map_sum, map_zero] at h2
  simp only [map_smul, hDl, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  rw [Algebra.smul_def, mul_one] at h2
  exact h2
end GlobalTheory.ConstHT
