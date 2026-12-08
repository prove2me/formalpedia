-- Prove2me | solution 3 for Formalism.MainNotions.N.K.Font.eL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:10.530907+00:00
-- url     : https://prove2.me/submissions/134d85b8-dcca-4691-960a-a4543f4678fe

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions
variable {Kf LL : Type} [Field Kf] [Field LL] (f : Kf ≃+* LL) {n r t : ℕ}
  (e : (Fin n → Kf) ≃ₗ[Kf] (Fin r → Kf) × (Fin t → Kf))
theorem solution (v : Fin n → LL) :
    eL f e v = (fun a => f ((e (fun b => f.symm (v b))).1 a), fun j _ => f ((e (fun b => f.symm (v b))).2 j)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold f.symm; first | rfl | simp_all | ring | omega | grind | aesop)
