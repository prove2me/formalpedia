-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafAWCutTw.twF_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T14:05:51.612155+00:00
-- url     : https://prove2.me/submissions/5ef69dd0-4e30-4421-a71e-10091ac1a245

import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyLocalizationBasic
import Definitions.hex_b9.hex_c7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafLocalizationPropertiesOfComponents
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Definitions.hex_9c.hex_8e.Def_Development_EtaleCohomology_TateTwists_TwFGenInjPf
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_51.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutTw
import Theorems.hex_cc.hex_41.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_twF_map_mk
import Theorems.hex_f5.hex_be.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_twF_single_pow
import Theorems.hex_10.hex_b6.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_sec_res
import Theorems.hex_3b.hex_34.Thm_LateralTheory_EtaleFoundations_GenConn_twF_map_mk
import Theorems.hex_30.hex_58.Thm_LateralTheory_EtaleFoundations_etale_locally_exists_primitive_root_of_unity_of_invertible_order
import Theorems.hex_9a.hex_74.Thm_LateralTheory_EtaleFoundations_etale_locally_kummer_roots_of_units_of_invertible_order
import Theorems.hex_ef.hex_e6.Thm_LateralTheory_EtaleFoundations_etale_locally_roots_of_unity_structure_of_exists_and_kummer
import Theorems.hex_f0.hex_70.Thm_LateralTheory_Fin_EtaleLocalPropertyBasicClosure_intersectionNumber_baseChange
import Theorems.hex_0f.hex_92.Thm_LateralTheory_Fin_EtaleSheafificationSectionsLocallyFromPresheaf_intersectionNumber_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleFoundations
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafAWCutTw
namespace LateralTheory.CohomologicalPurity.LeafAWCutTw
theorem _root_.solution (q : ℕ) [NeZero q] (i : ℤ) (V : Scheme.{0}) (ζ : Prim q Γ(V, ⊤)) (x : (twF q i).obj Γ(V, ⊤)) :
    Loc V fun W h => ∃ c : ℕ, Sec.res h (ofRings.sec (twF q i) V x) = c • twGen i (ζ.map h.appTop.hom) := by
  have L := LateralTheory.Fin.EtaleLocalPropertyBasicClosure.intersectionNumber_baseChange
  have hZ := (etale_locally_roots_of_unity_structure_of_exists_and_kummer etale_locally_exists_primitive_root_of_unity_of_invertible_order etale_locally_kummer_roots_of_units_of_invertible_order q V).2.1
  have key : Loc V fun W h => ∃ c : ℕ, ((twF q i).map h.appTop).hom x =
      c • (Submodule.Quotient.mk (Finsupp.single (ζ.map h.appTop.hom) 1) : (twF q i).obj Γ(W, ⊤)) := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction f using Finsupp.induction with
    | zero =>
      refine L.1 V _ fun W h => ⟨0, ?_⟩
      rw [zero_smul, Submodule.Quotient.mk_zero]
      exact map_zero ((twF q i).map h.appTop).hom
    | single_add ξ b g _ _ ih =>
      refine L.2.1 V _ _ (L.2.2.1 V _ _ (hZ ζ ξ) ih) fun W h ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ =>
        ⟨(b.down * ((a ^ i : (ZMod q)ˣ) : ZMod q)).val + c, ?_⟩
      rw [Submodule.Quotient.mk_add]
      refine (map_add ((twF q i).map h.appTop).hom _ _).trans ?_
      rw [hc, twF_map_mk, Finsupp.mapDomain_single,
        twF_single_pow q i _ (ζ.map h.appTop.hom) (ξ.map h.appTop.hom) a ha b, add_smul]
      rfl
  refine L.2.1 V _ _ key fun W h ⟨c, hc⟩ => ⟨c, ?_⟩
  rw [sec_res, hc]
  unfold twGen ofRings.sec
  exact map_nsmul _ _ _
end LateralTheory.CohomologicalPurity.LeafAWCutTw
