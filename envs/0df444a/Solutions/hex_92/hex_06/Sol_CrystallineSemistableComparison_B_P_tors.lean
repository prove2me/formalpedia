-- Prove2me | solution 1 for CrystallineSemistableComparison.B.P.tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:03.836472+00:00
-- url     : https://prove2.me/submissions/31358d03-3cd1-4a5b-81ca-a1a766fffb25

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7f.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_GamDat
import Definitions.hex_70.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FKstep
import Definitions.hex_71.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FTors
import Theorems.hex_11.hex_ad.Thm_CrystallineSemistableComparison_B_torsRLe_mul
import Theorems.hex_78.hex_90.Thm_CrystallineSemistableComparison_B_tors_resUpTo_mul
import Theorems.hex_b4.hex_59.Thm_CrystallineSemistableComparison_B_tors_tower
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_88.hex_10.Thm_CrystallineSemistableComparison_B_P_gam
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
namespace CrystallineSemistableComparison.B.P
theorem _root_.solution : ∀ d n : ℕ, ∃ N : ℕ, ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] (F : C ⥤ ModuleCat.{w} R) (j : C' ⥤ C) [j.Full] [j.Faithful] (U : UF C) (D : C) (A : Act j U d D) (L : Line j U) (s : R), Desc s F j → (∀ T, Acyc1 s (F.map (L.i.app T)).hom (F.map (L.γ.app T)).hom) → RI (s ^ N) n F A.ι := by
  intro d n
  obtain ⟨N₀, hN₀⟩ := CrystallineSemistableComparison.B.P.gam.{w, v, u, v', u'} n
  refine ⟨(d * (2 * n + 5) + 1) * N₀, ?_⟩
  intro R _ C _ C' _ F j _ _ U D A L s hD hA
  rw [pow_mul]
  unfold Act.ι
  refine hN₀ F j (Gam d) D A.γ (s ^ (d * (2 * n + 5) + 1)) (fun T => ?_) (fun t => ?_)
  · rw [pow_succ']
    exact tors_resUpTo_mul (hD T) _
  · obtain ⟨S, ir, η, g, h1, h2, h3, h4⟩ := tors_tower F j U L s n hA (j.obj t) d
    obtain ⟨c₀⟩ := A.ne t
    have h4' := h4.mul s
    rw [← pow_succ] at h4'
    refine ⟨S, A.act η (c₀ ≫ ir), ir, g, fun a => ?_, h1, fun t' c φ => ?_, h4'.2.1, h4'.2.2.1, h4'.2.2.2⟩
    · have e1 : A.act η (c₀ ≫ ir) ≫ (g a : S ⟶ S) =
          A.act (fun k => U.q S ^ (Multiplicative.toAdd a k)) (A.act η (c₀ ≫ ir)) := by
        rw [A.act_comp, Category.assoc, h1, ← A.act_mul]
        congr 1
        funext k
        exact h2 a k
      have e2 : (A.γ a : D ⟶ D) ≫ A.act η (c₀ ≫ ir) =
          A.act (fun k => U.q S ^ (Multiplicative.toAdd a k)) (A.act η (c₀ ≫ ir)) := by
        show A.act (fun k => U.q D ^ (Multiplicative.toAdd a k)) (𝟙 D) ≫ _ = _
        rw [A.act_comp, Category.id_comp]
        congr 1
        funext k
        rw [map_pow, U.map_q]
      rw [e1, e2]
    · obtain ⟨a, ha, hau⟩ := A.trans t' (c₀ ≫ φ) c
      obtain ⟨ψ, ⟨hψ1, hψ2⟩, hψu⟩ := h3 t' φ a
      refine ⟨ψ, ⟨?_, hψ1⟩, fun ψ' h' => ?_⟩
      · rw [A.act_comp, Category.assoc, hψ1, show (fun k => U.map ψ (η k)) = a from funext hψ2]
        exact ha
      · refine hψu ψ' ⟨h'.2, fun k => ?_⟩
        have hh := h'.1
        rw [A.act_comp, Category.assoc, h'.2] at hh
        exact congrFun (hau _ hh) k
end CrystallineSemistableComparison.B.P
