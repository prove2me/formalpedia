-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3.prW_NUW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:38:09.618644+00:00
-- url     : https://prove2.me/submissions/320b1d3e-a1b9-4eaf-8efd-22bfe89d5e61

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_7a.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding
import Theorems.hex_b3.hex_7c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_UW_orth
import Theorems.hex_5a.hex_3c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_fvec_lt
import Theorems.hex_da.hex_4f.Thm_PI_UnitaryGroupMassFormula_GsFr_fvec_lt
import Theorems.hex_9a.hex_2e.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_bvec_eI
import Theorems.hex_24.hex_31.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_N
import Theorems.hex_70.hex_dd.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_UW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {n h : B.Mat k r} (hn : n ∈ Nset k r)
    (hh : h ∈ UWset k r z) {q : Fin (2 * r + k + 1) → ℂ} (hq : ∀ b, herm (Hpk k r) q (fvec k r z b) = 0) :
    PI.UnitaryGroupMassFormula.GsFr.prW k r z (n *ᵥ (h *ᵥ q)) = h *ᵥ PI.UnitaryGroupMassFormula.GsFr.prW k r z q := by
  have hX : ∀ a : Fin r, (h *ᵥ q) (esI k r a) = 0 := fun a => by
    rw [← herm_bvec_eI (h *ᵥ q) a, ← fvec_lt z a]; exact UW_orth hh hq _
  rw [prW_N hn hX, prW_UW hz hh]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
