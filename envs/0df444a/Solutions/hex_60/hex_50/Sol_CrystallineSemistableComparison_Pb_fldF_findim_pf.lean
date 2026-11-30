-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.fldF_findim_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:00:00.132605+00:00
-- url     : https://prove2.me/submissions/d1f24a91-5465-4c8e-b876-469423113843

import Mathlib
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
import Definitions.hex_aa.hex_fb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ResidFinPf
import Theorems.hex_36.hex_73.Thm_CrystallineSemistableComparison_Pb_fldF_findim_pf_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [IsDomain R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (t : Fin (n + 1) → Rˣ) (Bu : Subalgebra K R) (hTB : torusS K t Finset.univ ≤ Bu) (hFG : Bu.FG)
    (hInt : ∀ b ∈ Bu, IsIntegral (torusS K t Finset.univ) b)
    (hFrac : ∀ r : R, ∃ b ∈ Bu, ∃ b' ∈ Bu, b' ≠ 0 ∧ r * b' = b) :
    FiniteDimensional (fldF K t) (FractionRing R) := by
  classical
  obtain ⟨s, hs⟩ := hFG

  let ψ : torusS K t Finset.univ →+* fldF K t :=
    ((algebraMap R (FractionRing R)).comp (torusS K t Finset.univ).val.toRingHom).codRestrict (fldF K t)
      (fun x => fldF_findim_pf_mem t x x.2)
  have hcomp : (algebraMap (fldF K t) (FractionRing R)).comp ψ =
      (algebraMap R (FractionRing R)).comp (algebraMap (torusS K t Finset.univ) R) := by
    ext x
    rfl

  have hint : ∀ x ∈ (s : Set R), IsIntegral (fldF K t) (algebraMap R (FractionRing R) x) := fun x hx =>
    IsIntegral.map_of_comp_eq ψ (algebraMap R (FractionRing R)) hcomp
      (hInt x (hs ▸ Algebra.subset_adjoin hx))
  let E := IntermediateField.adjoin (fldF K t) (algebraMap R (FractionRing R) '' (s : Set R))
  have : Finite (algebraMap R (FractionRing R) '' (s : Set R)) := (s.finite_toSet.image _).to_subtype
  have hE : FiniteDimensional (fldF K t) E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨x, hx, rfl⟩
    exact hint x hx)

  have hBu : Bu ≤ ((E.restrictScalars K).toSubalgebra).comap (IsScalarTower.toAlgHom K R (FractionRing R)) := by
    rw [← hs, Algebra.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, Subalgebra.mem_comap, IsScalarTower.coe_toAlgHom', IntermediateField.mem_toSubalgebra,
      IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
  have hmemB : ∀ b ∈ Bu, algebraMap R (FractionRing R) b ∈ E := fun b hb => by
    have := hBu hb
    rwa [Subalgebra.mem_comap, IsScalarTower.coe_toAlgHom', IntermediateField.mem_toSubalgebra,
      IntermediateField.mem_restrictScalars] at this

  have hmemR : ∀ r : R, algebraMap R (FractionRing R) r ∈ E := fun r => by
    obtain ⟨b, hb, b', hb', hb0, hrb⟩ := hFrac r
    have hne : algebraMap R (FractionRing R) b' ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb0
    have heq : algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) b / algebraMap R (FractionRing R) b' :=
      eq_div_of_mul_eq hne (by rw [← map_mul, hrb])
    rw [heq]
    exact div_mem (hmemB b hb) (hmemB b' hb')
  have htop : E = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨r, r', -, rfl⟩ := IsFractionRing.div_surjective (A := R) y
    exact div_mem (hmemR r) (hmemR r')
  have e : E ≃ₗ[fldF K t] FractionRing R :=
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
  exact e.finiteDimensional
end CrystallineSemistableComparison.Pb
