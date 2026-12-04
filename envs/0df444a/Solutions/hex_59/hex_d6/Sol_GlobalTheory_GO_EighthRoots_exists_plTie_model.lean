-- Prove2me | solution 1 for GlobalTheory.GO.EighthRoots.exists_plTie_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:06:40.713268+00:00
-- url     : https://prove2.me/submissions/2fdfa20d-8dcf-4029-8456-3d4cbef51a09

import Mathlib
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Theorems.hex_ba.hex_47.Thm_GlobalTheory_GO_EighthRoots_exists_fields_ok_eleven
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_0c.hex_8d.Thm_GlobalTheory_GO_exists_plTie_of_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.EighthRoots
namespace GlobalTheory.GO.EighthRoots
theorem _root_.solution :
    ∃ (X : Fields) (p : ℕ), X.Ok ∧ X.f = 2 ∧ ∀ (m r : ℕ) (lam : X.Tau → DomWeight (m + 1)) (c : ℤ),
      ∃ (O Kf : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Field Kf) (_ : Algebra O Kf)
        (P : Places p O Kf) (hm : P.m = m), P.r = r ∧ 0 < P.nV ∧
          ∃ T : PlTie X P, T.WtEq (congrArg (· + 1) hm.symm) lam c := by
  obtain ⟨X, hX, hf, hG, hab, hur, hin, hsp⟩ := exists_fields_ok_eleven
  exact ⟨X, 11, hX, hf, exists_plTie_of_core X hX.core hG hab 11 (by norm_num) (by norm_num) hur hin hsp⟩
end GlobalTheory.GO.EighthRoots
