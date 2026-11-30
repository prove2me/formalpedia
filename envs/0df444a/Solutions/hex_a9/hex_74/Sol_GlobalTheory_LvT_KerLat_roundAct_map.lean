-- Prove2me | solution 1 for GlobalTheory.LvT.KerLat.roundAct_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:39:14.027796+00:00
-- url     : https://prove2.me/submissions/bd5f558a-fcd3-4c83-ae5c-ab658561443d

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
import Theorems.hex_00.hex_8f.Thm_Formalism_GradedWeylDivisibility_ldtwist_map_rowAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
open Formalism.BasicNotions
namespace GlobalTheory.LvT.KerLat
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (lam : DomWeight n)
    (k : GL (Fin n) R) (g : MvPolynomial (Fin n × Fin n) R) :
    roundAct S n lam (Matrix.GeneralLinearGroup.map φ k) (map φ g) = map φ (roundAct R n lam k g) := by
  have hd : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map φ k) =
      Units.map φ.toMonoidHom (Matrix.GeneralLinearGroup.det k) := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map, Matrix.GeneralLinearGroup.val_det_apply]
    exact (φ.map_det (k : Matrix (Fin n) (Fin n) R)).symm
  unfold roundAct Formalism.UG.dwAct
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, ldtwist_map_rowAct, ← map_inv, detPow, detPow, hd,
    ← map_zpow, Units.coe_map]
  rfl
end GlobalTheory.LvT.KerLat
