-- Prove2me | solution 1 for LateralTheory.E.BinPf.DescEqv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:48.15229+00:00
-- url     : https://prove2.me/submissions/238182b8-9c78-431f-ae4d-de219ccbd05b

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_02.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafCover2Of
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
import Definitions.hex_82.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_DescEqvPf
import Theorems.hex_e4.hex_5a.Thm_LateralTheory_E_DescEqvPf_bij_of_sub
import Theorems.hex_a0.hex_66.Thm_LateralTheory_E_DescEqvPf_eqv_id
import Theorems.hex_16.hex_bf.Thm_LateralTheory_E_DescEqvPf_cover_coprod
import Theorems.hex_5a.hex_87.Thm_LateralTheory_E_DescEqvPf_sub_pb_coprod
import Theorems.hex_72.hex_dd.Thm_LateralTheory_E_DescEqvPf_cover_sch
import Theorems.hex_35.hex_1f.Thm_LateralTheory_E_DescEqvPf_sub_pb_sch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.E.BinPf
theorem _root_.solution : LateralTheory.E.BinPf.DescEqv := by
  intro H q A R0 R1 _ _ _ e i
  open LateralTheory.E.DescEqvPf in
  exact H.a4 (ZMod q) (coprod.inl : sp R0 ⟶ sp R0 ⨿ sp R1) coprod.inr
    (spMap ((RingHom.fst R0 R1).comp e.toRingHom)) (spMap ((RingHom.snd R0 R1).comp e.toRingHom)) _ (𝟙 _) (𝟙 _) (by rw [Category.id_comp]; exact coprod.inl_desc _ _)
    (by rw [Category.id_comp]; exact coprod.inr_desc _ _) (tw q i)
    (cover_coprod _ _) (cover_sch e) (eqv_id _ _) (eqv_id _ _)
    (fun n => by
      have := sub_pb_coprod (R := ZMod q) (sp R0) (sp R1) (tw q i) n
      have := sub_pb_sch (R := ZMod q) e (tw q i) n
      exact bij_of_sub _ _ n)
end LateralTheory.E.BinPf
