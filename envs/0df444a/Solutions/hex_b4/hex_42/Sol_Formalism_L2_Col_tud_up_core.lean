-- Prove2me | solution 1 for Formalism.L2.Col.tud_up_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T06:06:51.994973+00:00
-- url     : https://prove2.me/submissions/63337ec9-bd5c-43bf-a92b-b7cd5a929f95

import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Theorems.hex_99.hex_83.Thm_Formalism_L2_Col_tud_lat_move
import Theorems.hex_34.hex_cd.Thm_Formalism_L2_Col_tud_f_rep
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_09.Thm_Formalism_L2_Col_DecoSet_locP_LshKer_up
import Theorems.hex_de.hex_48.Thm_Formalism_L2_Col_DecoSet_upL_mem
import Theorems.hex_2f.hex_43.Thm_Formalism_L2_Col_DecoSet_up_val
import Theorems.hex_9d.hex_b9.Thm_Formalism_L2_Col_Deco_Ok_Lsh_le_at
import Theorems.hex_25.hex_bc.Thm_Formalism_L2_Col_Deco_Ok_N_le_Lsh
import Theorems.hex_87.hex_c2.Thm_Formalism_L2_Col_Deco_Ok_locP_Lsh
import Theorems.hex_d4.hex_17.Thm_Formalism_L2_Col_Deco_up_f
import Theorems.hex_02.hex_71.Thm_Formalism_L2_Col_localizationAt_upA
import Theorems.hex_df.hex_fa.Thm_Formalism_L2_Col_localizationAt_upN
import Theorems.hex_00.hex_f0.Thm_Formalism_L2_Col_tud_locP_L
import Theorems.hex_63.hex_e3.Thm_Formalism_L2_Col_tud_sameOff_up
import Theorems.hex_ba.hex_b5.Thm_Formalism_L2_Col_updn_move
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
open Formalism.L2.DIV (Pl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n ST SG) (c₀ : DiaG E ST) {v : HeightOneSpectrum (𝓞 F)} (d d' : DecoSet E n ST SG)
    (P : ST) (hov : IsOver v P.1) (hP : MoveHyp ST SG P) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2)
    {a : 𝓞 E} (ha : SepElt ST a) (x : d.lv P) (hx : d.fv P x = 1) (g₀ : UF E n × H) (hg₀ : g₀ • d' = d.upL P q x) :
    ∃ (γ : URat hc n) (η : UAd hc n) (κ : levU hc n ST SG H), ratHom hc n γ = g₀.1 ∧ levRed hc n ST SG H κ = g₀.2 ∧
      (∀ v', v' ≠ v → bc (prV (E := E) v') (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1) ∧
      bc (iA F E) (γ : GL (Fin n) E) * (ptOfD hc n ST SG c₀ d' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        (ptOfD hc n ST SG c₀ d : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * η * κ ∧
      localization₂ P.1.asIdeal (Formalism.L2.Forms.mulLat ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) d'.1.L) = localization₂ P.1.asIdeal d.1.Lsh ∧
      (∀ {w : Sp E n} {t : 𝓞 E}, t ∉ P.1.asIdeal → w ∈ d.1.Lsh → modP.rep x - t • w ∈ P.1.asIdeal • d.1.N →
        localization₂ P.1.asIdeal (Formalism.L2.Forms.mulLat ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) d'.1.Lsh) =
          localization₂ P.1.asIdeal (d.1.Lsh ⊔ Submodule.span (𝓞 E) {(algebraMap (𝓞 E) E q)⁻¹ • w})) ∧
      ∀ y ∈ d'.1.Lsh, d'.1.f P y = d.1.f P (q • (((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ y)) := by
  have hfr := tud_f_rep n ST SG d P hx
  have hd₁ : (d.upL P q x).1 = d.1.up P q (modP.rep x) := d.up_val P hP hq hq2 (modP.rep_mem x) hfr
  have hSO := tud_sameOff_up hc d P hP hq hq2 hov (modP.rep_mem x) hfr
  obtain ⟨γ, η, κ, hγ, hκ, hη, e⟩ := updn_move hc n ST SG H hS c₀ v d (d.upL P q x) d' hSO g₀ hg₀
  obtain ⟨hL, hLs, hf⟩ := tud_lat_move hc n ST SG H γ g₀ hγ d' _ hg₀ P
  refine ⟨γ, η, κ, hγ, hκ, hη, e, ?_, ?_, ?_⟩
  · rw [hL, tud_locP_L ha, DecoSet.locP_LshKer_up hP hq hq2 ha (d.upL_mem P hP hq hq2 hx) P]
  · intro w t ht hw hrw
    rw [hLs, (d.upL P q x).2.locP_Lsh ha P, show (d.upL P q x).1.N = upN P.1.asIdeal d.1.N (modP.rep x) from
      congrArg Deco.N hd₁, localizationAt_upN d.2.lat d.2.uni P.1 hP.ne (modP.rep_mem x)]
    exact localizationAt_upA hq hq2 d.2.N_le_Lsh (by rw [← d.2.locP_Lsh ha P]; exact le_locP _ _) hw ht hrw
  · intro y hy
    have hy1 : ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ y ∈ (d.upL P q x).1.Lsh := by
      rw [← hLs]; exact Submodule.mem_map_of_mem hy
    have hy2 := (d.upL P q x).2.Lsh_le_at ha P hy1
    rw [hf y, hd₁, Deco.up_f, if_pos]
    rw [hd₁] at hy2
    exact hy2
end Formalism.L2.Col
