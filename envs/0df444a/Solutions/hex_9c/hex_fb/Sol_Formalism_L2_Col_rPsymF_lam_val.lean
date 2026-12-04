-- Prove2me | solution 1 for Formalism.L2.Col.rPsymF_lam_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:36:01.89918+00:00
-- url     : https://prove2.me/submissions/ffcfc37e-0c0e-4afe-8ec8-6b3506ccbd48

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Theorems.hex_a0.hex_63.Thm_Formalism_L2_Col_chiSymF_val
import Theorems.hex_29.hex_f1.Thm_Formalism_L2_Col_r_eq_sym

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
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (w : {w // w ∈ Pr.vGs}) (M : ↥(rPsymF Ch w).H) :
    (((rPsymF Ch w).lam M : X.Kˣ) : X.K) =
      Ch.psi0 w (supSum R.r (SPsymF R.r R.k) (M.1 : Matrix (Fin R.r) (Fin R.r) (𝓞 X.E ⧸ w.1.asIdeal))) :=
  chiSymF_val (r_eq_sym R) (Ch.psi0 w) M
end Formalism.L2.Col
