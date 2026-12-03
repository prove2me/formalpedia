-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRO.good_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:21:49.970762+00:00
-- url     : https://prove2.me/submissions/5b8b339c-d298-4fcf-a964-a97ddd7ea1c0

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Theorems.hex_65.hex_b9.Thm_Formalism_FourierDecayAlt_P_NFRO_good_congr
import Theorems.hex_8b.hex_71.Thm_Formalism_FourierDecayAlt_P_NFRO_good_const
import Theorems.hex_03.hex_52.Thm_Formalism_FourierDecayAlt_P_NFRO_good_id
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_NFRO_good_conj
import Theorems.hex_14.hex_52.Thm_Formalism_FourierDecayAlt_P_NFRO_good_add
import Theorems.hex_dc.hex_e5.Thm_Formalism_FourierDecayAlt_P_NFRO_good_mul
import Theorems.hex_e7.hex_20.Thm_Formalism_FourierDecayAlt_P_NFRO_good_pow
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_c4.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx2_good_id
import Theorems.hex_6c.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_good_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (T : Module.End ℂ (RadSp k r z z' π π')) (a b : ℂ)
variable {T a b}
namespace Formalism.FourierDecayAlt.P.NFRO
theorem _root_.solution (ha : ∀ Φ Ψ : RadSp k r z z' π π', (Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' id (Φ : Fn k r (Wq →L[ℂ] Wp)) →
        (T Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' id (T Φ : Fn k r (Wq →L[ℂ] Wp)) + a • (Φ : Fn k r (Wq →L[ℂ] Wp)))
    (hb : ∀ Φ Ψ : RadSp k r z z' π π', (Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' (starRingEnd ℂ) (Φ : Fn k r (Wq →L[ℂ] Wp)) →
        (T Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' (starRingEnd ℂ) (T Φ : Fn k r (Wq →L[ℂ] Wp)) + b • (Φ : Fn k r (Wq →L[ℂ] Wp)))
    (ζ0 c : ℂ) (j l : ℕ) : Good T a b (fun x => c * mono ζ0 j l x) := by
  have h1 := good_add (good_id (b := b) ha) (good_const (T := T) (a := a) (b := b) (-ζ0))
  have h2 := good_add (good_conj (a := a) hb) (good_const (T := T) (a := a) (b := b) (-star ζ0))
  refine good_congr (good_mul (good_const c) (good_mul (good_pow h1 j) (good_pow h2 l))) (fun x => ?_)
  simp only [mono, id, sub_eq_add_neg]
  rfl
end Formalism.FourierDecayAlt.P.NFRO
