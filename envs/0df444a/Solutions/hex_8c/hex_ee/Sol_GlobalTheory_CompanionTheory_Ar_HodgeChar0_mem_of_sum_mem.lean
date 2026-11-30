-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeChar0.mem_of_sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:32:10.652776+00:00
-- url     : https://prove2.me/submissions/749680e4-2e54-4198-928e-c12cba222050

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_04.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RegularUnitPoints
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
import Theorems.hex_5d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_mem_eigSp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeChar0
variable {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {R : Subring Ω}
namespace GlobalTheory.CompanionTheory.Ar.HodgeChar0
theorem _root_.solution (P : Submodule R E) {O : Type} [CommRing O] (ρ : O →+* Module.End Ω E) {I : Type}
    [DecidableEq I] (σ : I → (O →+* Ω)) (hst : ∀ a, ∀ e ∈ P, ρ a e ∈ P) (hreg : ∀ s a, σ s a ∈ R)
    (hsep : ∀ s t, s ≠ t → ∃ a, σ s a ≠ σ t a ∧ (σ s a - σ t a)⁻¹ ∈ R) (A : Finset I) :
    ∀ f : I → E, (∀ s ∈ A, f s ∈ eigSp ρ (σ s)) → (∑ s ∈ A, f s) ∈ P → ∀ s ∈ A, f s ∈ P := by
  have smul_mem' : ∀ (c : Ω), c ∈ R → ∀ e ∈ P, c • e ∈ P := fun c hc e he => P.smul_mem (⟨c, hc⟩ : R) he
  induction A using Finset.induction_on with
  | empty => simp
  | insert t A ht ih =>
    intro f hf hsum
    rw [Finset.sum_insert ht] at hsum
    have key : ∀ s ∈ A, f s ∈ P := by
      intro s hs
      have hne : s ≠ t := fun e => ht (e ▸ hs)
      obtain ⟨a, ha, hinv⟩ := hsep s t hne
      have hg : (∑ u ∈ A, (σ u a - σ t a) • f u) ∈ P := by
        have e : (∑ u ∈ A, (σ u a - σ t a) • f u) =
            ρ a (f t + ∑ u ∈ A, f u) - σ t a • (f t + ∑ u ∈ A, f u) := by
          rw [map_add, map_sum, mem_eigSp_apply (hf t (Finset.mem_insert_self _ _)) a, smul_add, Finset.smul_sum]
          simp only [sub_smul, Finset.sum_sub_distrib]
          rw [Finset.sum_congr rfl fun u hu =>
            (mem_eigSp_apply (hf u (Finset.mem_insert_of_mem hu)) a).symm]
          abel
        rw [e]
        exact P.sub_mem (hst a _ hsum) (smul_mem' _ (hreg t a) _ hsum)
      have h1 := ih (fun u => (σ u a - σ t a) • f u)
        (fun u hu => (eigSp ρ (σ u)).smul_mem _ (hf u (Finset.mem_insert_of_mem hu))) hg s hs
      have h2 := smul_mem' _ hinv _ h1
      simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 ha)] using h2
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · have := P.sub_mem hsum (P.sum_mem key)
      simpa using this
    · exact key s hs
end GlobalTheory.CompanionTheory.Ar.HodgeChar0
