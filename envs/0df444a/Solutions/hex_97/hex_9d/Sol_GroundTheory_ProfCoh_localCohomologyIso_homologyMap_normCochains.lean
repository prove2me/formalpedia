-- Prove2me | solution 1 for GroundTheory.ProfCoh.localCohomologyIso_homologyMap_normCochains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:09.790274+00:00
-- url     : https://prove2.me/submissions/adefa3af-8bc9-4c07-8380-401e5a7d490f

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Theorems.hex_7a.hex_79.Thm_P2M_GroundTheory_ProfCoh_degZeroHomologyIso_hom_homology__db28bcdbb21f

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
theorem _root_.solution
    (y : (degZeroComplex (ModuleCat.of k (∀ w, Aᵣ w))).homology 0) :
    (localCohomologyIso Aᵣ 0).hom.hom ((HomologicalComplex.homologyMap (normCochains Aᵣ) 0).hom y) =
      fun w => normClass (Aᵣ w)
        ((show ∀ w, Aᵣ w from (degZeroHomologyIso (ModuleCat.of k (∀ w, Aᵣ w))).hom.hom y) w) := by
  obtain ⟨c, rfl⟩ := homologyπ_hom_surjective _ 0 y
  funext w
  rw [degZeroHomologyIso_hom_homologyπ, homologyMap_homologyπ_apply]
  change (HomologicalComplex.homologyMap (piProj _ w) 0).hom
      (((piComplex fun w => cochainsComplex (Aᵣ w)).homologyπ 0).hom
        ((HomologicalComplex.cyclesMap (normCochains Aᵣ) 0).hom c)) = _
  rw [homologyMap_homologyπ_apply]
  unfold normClass
  congr 1
  apply iCycles_hom_injective
  rw [iCycles_cyclesMap_apply, iCycles_cyclesMap_apply]
  exact ((cochainsComplex (Aᵣ w)).i_cyclesMk _ _ _ _).symm
end GroundTheory.ProfCoh
