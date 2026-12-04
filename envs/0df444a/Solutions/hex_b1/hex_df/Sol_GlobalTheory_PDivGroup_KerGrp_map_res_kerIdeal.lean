-- Prove2me | solution 1 for GlobalTheory.PDivGroup.KerGrp.map_res_kerIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:02.44362+00:00
-- url     : https://prove2.me/submissions/02dfb79e-8e39-4d89-96ed-cb061455bd6b

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHomStatement
import Definitions.hex_08.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocommOfSurjective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_22.hex_5b.Thm_GlobalTheory_PDiv_kerIdeal_of_surjective
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDivGroup.KerGrp
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra
namespace GlobalTheory.PDivGroup.KerGrp
namespace _root_.GlobalTheory.PDivGroup.KerGrp
theorem _root_.solution {p : ℕ} {k : Type} [CommRing k] {G H : _root_.GlobalTheory.PDivGroup p k} (u : G ⟶ H)
    (n : ℕ) : Ideal.map (G.res n : G.A (n + 1) →ₐ[k] G.A n) (_root_.GlobalTheory.PDiv.kerIdeal (u.app (n + 1))) =
      _root_.GlobalTheory.PDiv.kerIdeal (u.app n) := by
  have hc := congrArg (fun g : H.A (n + 1) →ₐc[k] G.A n =>
    ((g : H.A (n + 1) →ₐ[k] G.A n) :
      H.A (n + 1) →+* G.A n))
    (_root_.GlobalTheory.PDivGroup.Hom.comm u n)
  have hres : Ideal.map (H.res n : H.A (n + 1) →ₐ[k]
      H.A n) (_root_.GlobalTheory.PDiv.augIdeal k (H.A (n + 1))) =
      _root_.GlobalTheory.PDiv.augIdeal k (H.A n) :=
    _root_.GlobalTheory.PDiv.kerIdeal_of_surjective (H.10 n)
  unfold _root_.GlobalTheory.PDiv.kerIdeal
  change Ideal.map ((G.res n : G.A (n + 1) →ₐ[k]
      G.A n) : G.A (n + 1) →+* G.A n)
      (Ideal.map ((u.app (n + 1) : H.A (n + 1) →ₐ[k]
        G.A (n + 1)) : H.A (n + 1) →+* G.A (n + 1))
        (_root_.GlobalTheory.PDiv.augIdeal k (H.A (n + 1)))) =
    Ideal.map ((u.app n : H.A n →ₐ[k] G.A n) :
      H.A n →+* G.A n)
      (_root_.GlobalTheory.PDiv.augIdeal k (H.A n))
  rw [Ideal.map_map]

  rw [show ((G.res n : G.A (n + 1) →ₐ[k] G.A n) :
      G.A (n + 1) →+* G.A n).comp
      ((u.app (n + 1) : H.A (n + 1) →ₐ[k] G.A (n + 1)) :
        H.A (n + 1) →+* G.A (n + 1)) =
      ((u.app n : H.A n →ₐ[k] G.A n) :
        H.A n →+* G.A n).comp
      ((H.res n : H.A (n + 1) →ₐ[k] H.A n) :
        H.A (n + 1) →+* H.A n) from hc, ← Ideal.map_map]
  rw [← hres]
  rfl
end _root_.GlobalTheory.PDivGroup.KerGrp
end GlobalTheory.PDivGroup.KerGrp
