-- Prove2me | solution 1 for Formalism.L2.Col.tud_sameOff_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:37:57.345105+00:00
-- url     : https://prove2.me/submissions/3b41942a-90c3-474c-92b5-15f3e58f7b9f

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Theorems.hex_88.hex_6a.Thm_Formalism_L2_Col_tud_isOver_conj
import Theorems.hex_2f.hex_43.Thm_Formalism_L2_Col_DecoSet_up_val
import Theorems.hex_a3.hex_e5.Thm_Formalism_L2_Col_Deco_up_f_ne
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (d : DecoSet E n ST SG) (P : ST) (hP : MoveHyp ST SG P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) {v : HeightOneSpectrum (𝓞 F)} (hov : IsOver v P.1) {r : Sp E n}
    (hr : r ∈ d.1.N) (hfr : d.1.f P r = 1) : Deco.SameOff ST SG v d.1 (d.up P q r).1 := by
  rw [d.up_val P hP hq hq2 hr hfr]
  obtain ⟨-, -, h3, -, -⟩ := upN_spec d.2.lat d.2.uni P.1 hP.ne hr
  have hconj := tud_isOver_conj hc hov
  refine ⟨fun Q hQ => ?_, fun Q hQ => ?_, fun w _ => rfl⟩
  · exact (h3 Q (fun e => hQ (e ▸ hov)) (fun e => hQ (e ▸ hconj))).localization_eq.symm
  · exact (Deco.up_f_ne d.1 P q r (fun e => hQ (by rw [e]; exact hov))).symm
end Formalism.L2.Col
