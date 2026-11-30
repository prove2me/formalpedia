-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_inclHom_d57d1f9cdc04
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:28.854667+00:00
-- url     : https://prove2.me/submissions/8de8cf20-a9a6-42f6-8d6a-4e7333bd65dd

import Mathlib
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelWithBaseLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts)
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {S' : Type} [CommRing S'] [Algebra S S'] [Algebra S' Ω] [IsScalarTower S S' Ω]
  (M : Submonoid S) [IsLocalization M S']
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A : Subalgebra S Ω) (A' : Subalgebra S' Ω) (hle : ∀ a ∈ A, a ∈ A')
    (hden : ∀ a ∈ A', ∃ m ∈ M, algebraMap S Ω m * a ∈ A) :
    letI := (inclHom A A' hle).toAlgebra
    IsLocalization (M.map (algebraMap S A)) A' := by
  let _ := (inclHom A A' hle).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    obtain ⟨hne, hmem, hinv⟩ := algebraMap_mem_units M hm A'
    refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext ?_)
    show algebraMap S Ω m * (algebraMap S Ω m)⁻¹ = 1
    exact mul_inv_cancel₀ hne
  · intro z
    obtain ⟨m, hm, h⟩ := hden z z.2
    refine ⟨(⟨_, h⟩, ⟨algebraMap S A m, Submonoid.mem_map_of_mem _ hm⟩), Subtype.ext ?_⟩
    show (z : Ω) * algebraMap S Ω m = algebraMap S Ω m * z
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have h' : ((algebraMap A A' x : A') : Ω) = (algebraMap A A' y : A') := congrArg Subtype.val hxy
    rw [show x = y from Subtype.ext h']
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
