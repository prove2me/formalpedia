-- Prove2me | solution 1 for Formalism.L2.Col.tam_upL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:52.382487+00:00
-- url     : https://prove2.me/submissions/66f1e4c2-50e9-4245-9753-883100435bce

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_09.Thm_Formalism_L2_Col_DecoSet_locP_LshKer_up
import Theorems.hex_de.hex_48.Thm_Formalism_L2_Col_DecoSet_upL_mem
import Theorems.hex_2f.hex_43.Thm_Formalism_L2_Col_DecoSet_up_val
import Theorems.hex_9d.hex_b9.Thm_Formalism_L2_Col_Deco_Ok_Lsh_le_at
import Theorems.hex_25.hex_bc.Thm_Formalism_L2_Col_Deco_Ok_N_le_Lsh
import Theorems.hex_87.hex_c2.Thm_Formalism_L2_Col_Deco_Ok_locP_Lsh
import Theorems.hex_d4.hex_17.Thm_Formalism_L2_Col_Deco_up_f
import Theorems.hex_a3.hex_e5.Thm_Formalism_L2_Col_Deco_up_f_ne
import Theorems.hex_02.hex_71.Thm_Formalism_L2_Col_localizationAt_upA
import Theorems.hex_df.hex_fa.Thm_Formalism_L2_Col_localizationAt_upN
import Theorems.hex_34.hex_cd.Thm_Formalism_L2_Col_tud_f_rep
import Theorems.hex_00.hex_f0.Thm_Formalism_L2_Col_tud_locP_L
import Theorems.hex_63.hex_e3.Thm_Formalism_L2_Col_tud_sameOff_up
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {ST SG : Finset (Pl E)}
include hc
namespace Formalism.L2.Col
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (d : DecoSet E n ST SG) (P : ST) (hov : IsOver v P.1) (hP : MoveHyp ST SG P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) {a : 𝓞 E} (ha : SepElt ST a) (x : d.lv P) (hx : d.fv P x = 1) :
    Deco.SameOff ST SG v d.1 (d.upL P q x).1 ∧
      localization₂ P.1.asIdeal (d.upL P q x).1.L = localization₂ P.1.asIdeal d.1.Lsh ∧
      (∀ {w : Sp E n} {t : 𝓞 E}, t ∉ P.1.asIdeal → w ∈ d.1.Lsh → modP.rep x - t • w ∈ P.1.asIdeal • d.1.N →
        localization₂ P.1.asIdeal (d.upL P q x).1.Lsh =
          localization₂ P.1.asIdeal (d.1.Lsh ⊔ Submodule.span (𝓞 E) {(algebraMap (𝓞 E) E q)⁻¹ • w})) ∧
      (∀ y ∈ (d.upL P q x).1.Lsh, (d.upL P q x).1.f P y = d.1.f P (q • y)) ∧
      ∀ P' : ST, P' ≠ P → (d.upL P q x).1.f P' = d.1.f P' := by
  have hfr := tud_f_rep n ST SG d P hx
  have hd₁ : (d.upL P q x).1 = d.1.up P q (modP.rep x) := d.up_val P hP hq hq2 (modP.rep_mem x) hfr
  have hSO := tud_sameOff_up hc d P hP hq hq2 hov (modP.rep_mem x) hfr
  refine ⟨hSO, ?_, ?_, ?_, ?_⟩
  · rw [tud_locP_L ha, DecoSet.locP_LshKer_up hP hq hq2 ha (d.upL_mem P hP hq hq2 hx) P]
  · intro w t ht hw hrw
    rw [(d.upL P q x).2.locP_Lsh ha P, show (d.upL P q x).1.N = upN P.1.asIdeal d.1.N (modP.rep x) from
      congrArg Deco.N hd₁, localizationAt_upN d.2.lat d.2.uni P.1 hP.ne (modP.rep_mem x)]
    exact localizationAt_upA hq hq2 d.2.N_le_Lsh (by rw [← d.2.locP_Lsh ha P]; exact le_locP _ _) hw ht hrw
  · intro y hy
    have hy2 := (d.upL P q x).2.Lsh_le_at ha P hy
    rw [hd₁, Deco.up_f, if_pos]
    rw [hd₁] at hy2
    exact hy2
  · intro P' hP'
    rw [hd₁]
    exact Deco.up_f_ne d.1 P q _ hP'
end Formalism.L2.Col
