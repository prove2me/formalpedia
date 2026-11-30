-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_CupSpec_sub___val_e555091f7cc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:41:17.426139+00:00
-- url     : https://prove2.me/submissions/6eaf1a42-dbe3-4687-bcc2-59adbebe203a

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_27.hex_0a.Thm_P2M_GlobalTheory_EtC_CupSpec___val_b5bb7eb30f30

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution {N j l : ℕ} (h : j + l ≤ N) (i : Fin (N + 2)) (v : Fin (l + 1)) :
    (((SimplexCategory.subinterval j l h ≫ SimplexCategory.δ i).toOrderHom v : Fin (N + 2)) : ℕ) =
      if (v : ℕ) + j < i then (v : ℕ) + j else v + j + 1 :=
  δ_val i ((SimplexCategory.subinterval j l h).toOrderHom v)
end GlobalTheory.EtC.CupSpec
