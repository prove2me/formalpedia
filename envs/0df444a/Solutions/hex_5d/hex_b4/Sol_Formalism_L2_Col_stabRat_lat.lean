-- Prove2me | solution 1 for Formalism.L2.Col.stabRat_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:27.540681+00:00
-- url     : https://prove2.me/submissions/115b7f1a-d906-474d-8cb0-4f6174308493

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_db.hex_28.Thm_Formalism_L2_Col_rlc_ratHom_stabRat
import Theorems.hex_39.hex_95.Thm_Formalism_L2_Col_rlc_ratHom_apply
import Theorems.hex_db.hex_e7.Thm_Formalism_L2_Col_Deco_L_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (d : DecoSet E n ST SG) (a : MulAction.stabilizer (UF E n × H) d) (x : Fin n → E) :
    x ∈ d.1.L ↔ (((stabRat hc n ST SG H d a : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ x) ∈ d.1.L := by
  have h0 : a.1 • d = d := MulAction.mem_stabilizer_iff.1 a.2
  have h1 : (a.1 • d).1.L = d.1.L := by rw [h0]
  rw [rlc_smul_val, Deco.L_act] at h1
  rw [← rlc_ratHom_apply, rlc_ratHom_stabRat]
  conv_rhs => rw [← h1]
  rw [mem_gmap, LinearEquiv.symm_apply_apply]
end Formalism.L2.Col
