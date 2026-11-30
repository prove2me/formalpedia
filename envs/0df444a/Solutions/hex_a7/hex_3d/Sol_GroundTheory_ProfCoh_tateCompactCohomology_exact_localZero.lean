-- Prove2me | solution 1 for GroundTheory.ProfCoh.tateCompactCohomology_exact_localZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:36:45.39896+00:00
-- url     : https://prove2.me/submissions/1b93688c-c987-4be7-94b9-7323c8ea6f98

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Theorems.hex_cb.hex_7e.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__4c91b0b7bf6d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  (A : Rep.{u} k G) [IsDiscreteRep A] (Aᵥ : ∀ v, Rep.{u} k (H v))
  [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
  (Aᵣ : ∀ w, Rep.{u} k (F w)) [∀ w, IsDiscreteRep (Aᵣ w)]
  (ar : ∀ w, Rep.res (ψ w).toMonoidHom A ⟶ Aᵣ w)
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    (ShortComplex.mk _ _ (tateGlobalZeroToLocal_tateLocalToCompact φ ψ A Aᵥ a Aᵣ ar)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (mappingCoconeNat.homology_exact₁ (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) 0)
  exact ShortComplex.isoMk (tateGlobalCohomologyZeroIso A Aᵣ) (tateLocalCohomologyIso Aᵥ Aᵣ 0)
    (Iso.refl _) (Iso.hom_inv_id_assoc _ _)
    ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm)
end GroundTheory.ProfCoh
