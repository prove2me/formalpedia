-- Prove2me | solution 1 for GlobalTheory.HL.GlobalOrbits.lrel_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:57:36.397123+00:00
-- url     : https://prove2.me/submissions/e01d93a0-b10e-4e8b-a224-3116ba135c0e

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_1a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLatticesStatement
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueGlobalLatticeOfLocalLatticesStatement
import Definitions.hex_41.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproxStabStatement
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeUniqueTermAlmostAllPlacesStatement
import Definitions.hex_d7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalHermitianFramesTermsOrbitsLocal
import Theorems.hex_eb.hex_cd.Thm_GlobalTheory_HL_GlobalOrbits_mem_rat
import Theorems.hex_6b.hex_d4.Thm_GlobalTheory_HL_GlobalOrbits_smul_eq_of_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_99.hex_e2.Thm_GlobalTheory_HL_FrameClose_inv_mem
import Theorems.hex_e9.hex_59.Thm_GlobalTheory_HL_RatExt_rational_extend
import Theorems.hex_75.hex_76.Thm_GlobalTheory_HL_TermBasic_term_basic
import Theorems.hex_1a.hex_5a.Thm_GlobalTheory_T_exists_mem_St_approximating_local_elements
import Theorems.hex_7c.hex_6e.Thm_GlobalTheory_T_numberField_lattice_determined_by_local_lattices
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
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GlobalOrbits
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {A : Places F E sig} {r k : ℕ}
namespace GlobalTheory.HL.GlobalOrbits
theorem _root_.solution (G : GFrames A r k) {d : G.Dat} {Γ Γ' : G.Lt} (hT : G.IsTerm d Γ)
    (hL' : Submodule.IsLattice E Γ') (H : ∀ p, ∃ h ∈ (G.S p).St, A.lat p Γ' = h • A.lat p Γ) :
    G.LRel Γ Γ' := by
  have recΓ := GlobalTheory.T.numberField_lattice_determined_by_local_lattices A _ Γ hT.1
  have recΓ' := GlobalTheory.T.numberField_lattice_determined_by_local_lattices A _ Γ' hL'
  let n : ∀ p, (G.S p).GLV := fun p => if A.lat p Γ' = A.lat p Γ then 1 else (H p).choose
  have hn : ∀ p, n p ∈ (G.S p).St ∧ A.lat p Γ' = n p • A.lat p Γ := by
    intro p
    by_cases hp : A.lat p Γ' = A.lat p Γ
    · simp only [n, if_pos hp]; exact ⟨(G.S p).St.one_mem, by rw [one_smul]; exact hp⟩
    · simp only [n, if_neg hp]; exact (H p).choose_spec
  have hfin : {p | n p ∉ (G.S p).K0}.Finite := by
    refine (recΓ.2.2.union recΓ'.2.2).subset fun p hp => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    apply hp
    have : A.lat p Γ' = A.lat p Γ := by rw [hc.1, hc.2]
    simp only [n, if_pos this]
    exact (G.S p).K0.one_mem
  have hc : {p | ¬ ∃ u : (𝒪[(A.loc p).Fp])ˣ,
      ((u : 𝒪[(A.loc p).Fp]) : (A.loc p).Fp) = (((fun _ => 1 : ∀ p, ((A.loc p).Fp)ˣ) p) : (A.loc p).Fp)}.Finite :=
    Set.finite_empty.subset fun p hp => hp ⟨1, by simp⟩
  obtain ⟨g, hg, hgp⟩ := GlobalTheory.T.exists_mem_St_approximating_local_elements A r k G Γ hT.1 (fun _ => 1) hc n (fun p => (hn p).1) hfin
  have hloc : ∀ p, A.lat p Γ' = A.lat p (Γ.map ((g : G.V →ₗ[E] G.V).restrictScalars (𝓞 E))) := by
    intro p
    haveI := (A.loc p).lf
    haveI := (A.loc p).char0
    obtain ⟨g', hg'St, he⟩ := mem_rat hg p
    obtain ⟨-, hsub⟩ := hgp p g' he
    have hSD := (TermBasic.term_basic _ _ _ _ _ _ (hT.2 p)).1
    have hmem : (n p)⁻¹ * g' ∈ (G.S p).St := (G.S p).St.mul_mem ((G.S p).St.inv_mem (hn p).1) hg'St
    have hu : (n p)⁻¹ * g' ∈ isomG (A.L p) (G.S p).Hm :=
      (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hmem).1).1).1
    have hle : ∀ x ∈ A.lat p Γ, ((n p)⁻¹ * g') x ∈ A.lat p Γ := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hsub x hx
      have h2 : ((n p)⁻¹ * g') x = x + y := by
        have h3 : (n p).symm (g' x) = ((n p)⁻¹ * g') x := rfl
        rw [← h3, ← sub_eq_iff_eq_add', hxy]
        simp
      rw [h2]
      exact add_mem hx hy
    have hst := smul_eq_of_le (A.L p) _ _ hSD _ hu hle
    rw [(RatExt.rational_extend A _ p).2.2.2.1 g g' Γ he, (hn p).2]
    rw [show g' • A.lat p Γ = n p • (((n p)⁻¹ * g') • A.lat p Γ) by
      rw [← mul_smul, mul_inv_cancel_left], hst]
  refine ⟨g, hg, le_antisymm ?_ ?_⟩
  · intro x hx
    refine (recΓ'.1 x).2 fun p => ?_
    rw [hloc p]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  · intro x hx
    have hx' := (recΓ'.1 x).1 hx
    refine ⟨g.symm x, (recΓ.1 _).2 fun p => ?_, by simp⟩
    obtain ⟨g', -, he⟩ := mem_rat hg p
    have h1 := hx' p
    rw [hloc p, (RatExt.rational_extend A _ p).2.2.2.1 g g' Γ he] at h1
    have h2 : A.bc p x = g' • A.bc p (g.symm x) := by
      change _ = g' (A.bc p (g.symm x))
      rw [he, LinearEquiv.apply_symm_apply]
    rw [h2] at h1
    obtain ⟨y, hy, hy'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h1
    rw [smul_left_cancel_iff] at hy'
    exact hy' ▸ hy
end GlobalTheory.HL.GlobalOrbits
