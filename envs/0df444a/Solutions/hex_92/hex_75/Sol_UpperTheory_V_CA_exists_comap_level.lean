-- Prove2me | solution 1 for UpperTheory.V.CA.exists_comap_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:56:30.225061+00:00
-- url     : https://prove2.me/submissions/d291e812-083b-4ae9-8ef0-de4dfc2a37f9

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_66.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DFactor
import Definitions.hex_dd.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DkerOfKills
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_2d.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsOpenNormalSubgroupKillsOfGroupDetLawIsCont
import Definitions.hex_16.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UQuot
import Theorems.hex_ea.hex_84.Thm_UpperTheory_V_CA_coord_ext
import Theorems.hex_45.hex_0f.Thm_UpperTheory_V_CA_coord_map
import Theorems.hex_5e.hex_97.Thm_UpperTheory_V_CA_coord_comap
import Theorems.hex_95.hex_d9.Thm_UpperTheory_V_CA_exists_comap_quot
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a4.hex_74.Thm_UpperTheory_V_CA_exists_openNormalSubgroup_kills_of_groupDetLaw_isCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.CA
variable {n : ℕ} {A G : Type} [CommRing A] [Group G]
namespace UpperTheory.V.CA
theorem _root_.solution [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (D : GDet n A G) (I : Ideal A) (hc : D.IsCont I) {N : ℕ} (hN : I ^ N = ⊥) :
    ∃ H : OpenNormalSubgroup G, ∀ (K : Subgroup G) [K.Normal], K ≤ H.toSubgroup →
      ∃ D0 : GDet n A (G ⧸ K), D0.comap (QuotientGroup.mk' K) = D := by
  obtain ⟨H, hH⟩ := exists_openNormalSubgroup_kills_of_groupDetLaw_isCont D I hc N
  refine ⟨H, fun K _ hK => ?_⟩
  obtain ⟨D1, h1⟩ := exists_comap_quot _ K fun h hh => hH h (hK hh)
  let g : A ⧸ I ^ N →+* A := Ideal.Quotient.lift _ (RingHom.id A) fun a ha => by simpa [hN] using ha
  refine ⟨D1.map g, coord_ext fun t => ?_⟩
  rw [coord_comap, coord_map, ← coord_comap, h1, coord_map]
  rfl
end UpperTheory.V.CA
