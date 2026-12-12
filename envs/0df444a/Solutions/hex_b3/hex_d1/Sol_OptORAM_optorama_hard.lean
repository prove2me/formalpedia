-- Prove2me | solution 1 for OptORAM.optorama_hard
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T18:36:21.50835+00:00
-- url     : https://prove2.me/submissions/e8e37b79-f0cc-40b4-a647-8b070c6462d0

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge
import Theorems.hex_29.hex_d3.Thm_OptHT_comb_ht_xa
import Theorems.hex_22.hex_da.Thm_OptCompact_tight_compaction
import Theorems.hex_4d.hex_e2.Thm_OptShuffle_intersperse_multi
import Theorems.hex_c2.hex_7b.Thm_OptShuffle_intersperse_rd
import Theorems.hex_49.hex_66.Thm_OptShuffle_perfect_orp
import Theorems.hex_c8.hex_33.Thm_OptORAM_perfect_oram_960
import Theorems.hex_f2.hex_f9.Thm_OptORAM_optorama_cost
import Theorems.hex_cd.hex_6c.Thm_OptORAM_optorama_real_ctrl
import Theorems.hex_eb.hex_80.Thm_OptORAM_optorama_hyb
import Theorems.hex_76.hex_55.Thm_OptORAM_optorama_item
import Theorems.hex_65.hex_f6.Thm_OptORAM_optorama_bridge
set_option autoImplicit false
set_option autoImplicit false
section
namespace OblivRAMLib
open OblivRAM
theorem close_mono {α : Type*} {p q : PMF α} {ε ε' : ℝ} (h : Close p q ε) (hε : ε ≤ ε') :
    Close p q ε' := fun E => (h E).trans hε
end OblivRAMLib
end
section
set_option autoImplicit false
namespace Headline.HInst
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (CP CX CB cCL cCE cCB : ℕ → ℕ)
theorem sec : StatSecure (NPv N lam) (MPv hC h) (fPv hC h) (fun _ => 0) :=
  (Classical.choose_spec (Classical.choose_spec (pex (N := N) (lam := lam) hC h))).2.1
end inst
end Headline.HInst
end
section
namespace Headline
open OblivRAM OblivRAMLib
def HardStmt : Prop :=
  ∀ (w N lam : ℕ), 1 ≤ N → 32 * N ≤ 2 ^ w → 2 ^ 16 ≤ lam →
    Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16 →
    (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam →
    (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w →
    2 ^ 50 < Nat.clog 2 N + 1 →
    ∃ (M : Machine w 1021) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)),
      CostBound N M fuel (costBound N lam) (2 ^ 1200 * (N + Nat.log 2 lam ^ 12)) ∧
      ∀ (A : Adversary w N) (T : ℕ), 1 ≤ T → T ≤ 2 ^ w →
        Close (realExp M fuel A T) (idealExp Sim A T)
          ((T : ℝ) * ((N : ℝ) + 1) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹)
variable {w K N : ℕ}
theorem err_nonneg (w N lam T : ℕ) : 0 ≤ err w N lam T := by
  unfold err; split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · norm_num
end Headline
end
section
set_option autoImplicit false
namespace Headline.HErr
open OblivRAM OblivRAMLib Headline.Inst Headline.RInst Headline.HInst Headline.HBud Headline.HSched
open scoped ENNReal
section transfer
variable {α β : Type*}
theorem outer_compl (p : PMF β) (E : Set β) :
    p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← PMF.tsum_coe p]
  exact tsum_congr fun b => Set.indicator_self_add_compl_apply E p b
theorem outer_ne_top (p : PMF β) (E : Set β) : p.toOuterMeasure E ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← outer_compl p E]; exact le_self_add)
theorem image_le (p : PMF α) (q : PMF β) (g : β → α) (hg : Function.Injective g) (B : Set β)
    (hpq : ∀ b ∈ B, p (g b) ≤ q b) (S : Set β) (hS : S ⊆ B) :
    p.toOuterMeasure (g '' S) ≤ q.toOuterMeasure S := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have e : ∑' a, (g '' S).indicator p a = ∑' b, (g '' S).indicator p (g b) := by
    refine (hg.tsum_eq ?_).symm
    intro a ha
    rw [Function.mem_support] at ha
    obtain ⟨b, -, rfl⟩ := Set.mem_of_indicator_ne_zero ha
    exact ⟨b, rfl⟩
  rw [e]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hb : b ∈ S
  · rw [Set.indicator_of_mem (Set.mem_image_of_mem g hb), Set.indicator_of_mem hb]
    exact hpq b (hS hb)
  · rw [Set.indicator_of_notMem (fun h => hb ((hg.mem_set_image).1 h))]
    exact bot_le
theorem close_transfer (p : PMF α) (q r : PMF β) (g : β → α) (hg : Function.Injective g) (B : Set β)
    (hr : ∀ b ∉ B, r b = 0) (hpq : ∀ b ∈ B, p (g b) ≤ q b) (δ : ℝ)
    (h : Close p (r.map g) δ) : Close q r δ := by
  classical
  have key : ∀ E : Set β, (r.toOuterMeasure E).toReal ≤ (q.toOuterMeasure E).toReal + δ := by
    intro E
    have h1 : r.toOuterMeasure E = r.toOuterMeasure (E ∩ B) := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun b => ?_
      by_cases hb : b ∈ B
      · by_cases hE : b ∈ E
        · rw [Set.indicator_of_mem hE, Set.indicator_of_mem (show b ∈ E ∩ B from ⟨hE, hb⟩)]
        · rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem (fun h => hE h.1)]
      · rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp [hr b hb]
    have h2 : (r.map g).toOuterMeasure (g '' (E ∩ B)) = r.toOuterMeasure (E ∩ B) := by
      rw [PMF.toOuterMeasure_map_apply, hg.preimage_image]
    have h3 := image_le p q g hg B hpq (E ∩ B) Set.inter_subset_right
    have h4 : q.toOuterMeasure (E ∩ B) ≤ q.toOuterMeasure E :=
      q.toOuterMeasure.mono Set.inter_subset_left
    have hc := h (g '' (E ∩ B))
    rw [abs_le] at hc
    have e1 : (r.toOuterMeasure E).toReal = ((r.map g).toOuterMeasure (g '' (E ∩ B))).toReal := by
      rw [h2, h1]
    have e2 : (p.toOuterMeasure (g '' (E ∩ B))).toReal ≤ (q.toOuterMeasure E).toReal :=
      ENNReal.toReal_mono (outer_ne_top q E) (h3.trans h4)
    linarith [hc.1]
  intro E
  have k1 := key E
  have k2 := key Eᶜ
  have c1 := outer_compl q E
  have c2 := outer_compl r E
  have t1 : (q.toOuterMeasure E).toReal + (q.toOuterMeasure Eᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (outer_ne_top q E) (outer_ne_top q Eᶜ), c1, ENNReal.toReal_one]
  have t2 : (r.toOuterMeasure E).toReal + (r.toOuterMeasure Eᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (outer_ne_top r E) (outer_ne_top r Eᶜ), c2, ENNReal.toReal_one]
  rw [abs_le]
  constructor <;> linarith
end transfer
end Headline.HErr
end
section
set_option autoImplicit false
namespace Headline.HFinal
open OblivRAM Headline.WOram Headline.WIdeal Headline.PRun Headline.PForm Headline.PProc
section gen
variable {α β : Type*}
theorem bind_le_supp {γ : Type*} (μ : PMF α) (f : α → PMF β) (g : α → PMF γ) (y : β) (z : γ)
    (h : ∀ a ∈ μ.support, f a y ≤ g a z) : (μ.bind f) y ≤ (μ.bind g) z := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_right (h a ha) _
  · rw [(PMF.apply_eq_zero_iff μ a).2 ha, zero_mul, zero_mul]
end gen
end Headline.HFinal
end
section
set_option autoImplicit false
namespace Headline.WIPub
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.WOram Headline.WSched Headline.WOL Headline.Access Headline.DView Headline.CCall Headline.HSched CombX.Call
section final
theorem gI_inj {β : Type} : Function.Injective (gI (β := β)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [gI]
end final
end Headline.WIPub
end
section
set_option autoImplicit false
namespace Headline.HFinal
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
theorem close_mono {α : Type*} {p q : PMF α} {e e' : ℝ} (h : Close p q e) (he : e ≤ e') : Close p q e' :=
  fun E => (h E).trans he
end Headline.HFinal
end
section
set_option autoImplicit false
namespace Headline.Pub
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal Headline.PData
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem sec_cut (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (Sim0 : ℕ → PMF (List Trace))
    (hS0 : ∀ (B : Adversary w (NPv N lam)) (T : ℕ),
      Close (realExp (MPv hC h) (fPv hC h) B T) (idealExp Sim0 B T) 0)
    (fuel : ℕ)
    (hfuel : ∀ (A : Adversary w N) (T : ℕ) (hh : Hist w),
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => (Sim0 (ipI hX hC h T)).bind fun L =>
          cLawI hX hC h O A L T) (some hh) ≤ realExp (MI hX hC h) fuel A T (some hh))
    (A : Adversary w N) (T : ℕ) (hT : T ≤ 2 ^ w) :
    Close (realExp (MI hX hC h) fuel A T) (idealExp (HFinal.SimF hX hC h (WRelQ.QI hX hC h) Sim0) A T)
      (Headline.err w N lam T) := by
  have hNL : N ≤ 2 ^ w - 1 := by have := h.hNw; have := h.hN; omega
  have B : Adversary w (NPv N lam) := fun _ => ⟨false, ⟨0, NP_pos⟩, Word.zero w⟩
  set μ := Sim0 (ipI hX hC h T) with hμ
  have hcl := RandAdv.close_mixture μ
    (fun L => (PMF.uniformOfFintype (Oracle w)).bind fun O => worldI hX hC h A T 0 O L)
    (fun L => (PMF.uniformOfFintype (Oracle w)).bind fun O => worldI hX hC h A T (T / 2 ^ l0 lam) O L)
    (fun L _ => OptORAM.optorama_hyb hX hC h A T hT L)
  rw [hμ, OptORAM.optorama_item hX hC h A T Sim0] at hcl
  refine HFinal.close_mono (HErr.close_transfer _ _ _ WIPub.gI WIPub.gI_inj (Set.range some) ?_ ?_ _ hcl) ?_
  · intro b hb
    simp only [idealExp, PMF.map_apply]
    refine ENNReal.tsum_eq_zero.2 fun S => if_neg fun e => hb ⟨_, e.symm⟩
  · rintro _ ⟨hh, rfl⟩
    show _ ≤ (realExp _ fuel A T) (some hh)
    calc _ ≤ (μ.bind fun L => (PMF.uniformOfFintype (Oracle w)).bind fun O => cLawI hX hC h O A L T) (some hh) := by
          refine HFinal.bind_le_supp μ _ _ _ _ fun L hL => HFinal.bind_le_supp _ _ _ _ _ fun O _ => ?_
          exact OptORAM.optorama_bridge hX hC h ht O A hNL B T hT (hS0 B _) L hL hh
      _ = ((PMF.uniformOfFintype (Oracle w)).bind fun O => μ.bind fun L => cLawI hX hC h O A L T) (some hh) := by
          rw [PMF.bind_comm]
      _ ≤ _ := hfuel A T hh
  · have e := Headline.err_nonneg w N lam T
    linarith
end inst
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem hard_cut (hX : CombXAStmt) (hC : AccC) : HardStmt := by
  intro w N lam hN hNw hlam hx ht hw hL
  have h : Hard w N lam := ⟨hN, hNw, hlam, hx, hw, hL⟩
  obtain ⟨Sim0, hS0⟩ := sec hC h
  obtain ⟨fuel, hfuel⟩ := OptORAM.optorama_real_ctrl hX hC h
  refine ⟨_, fuel, HFinal.SimF hX hC h (WRelQ.QI hX hC h) Sim0,
    OptORAM.optorama_cost hX hC w N lam hN hNw hlam hx ht hw hL fuel, fun A T _ hT => ?_⟩
  have := sec_cut hX hC h ht Sim0 hS0 fuel (hfuel Sim0 hS0) A T hT
  unfold Headline.err at this
  rwa [if_pos hT] at this
end Headline.Pub
end

-- ===== solution =====
open OblivRAM

theorem solution (w N lam : ℕ) (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w) (hlam : 2 ^ 16 ≤ lam)
    (hlam' : Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16)
    (htriv : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
    (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w)
    (hL : 2 ^ 50 < Nat.clog 2 N + 1) :
    ∃ (M : Machine w 1021) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)),
      CostBound N M fuel
        (fun T => 2 ^ 1200 * (T : ℝ) * ((Nat.clog 2 N : ℝ) +
          (Nat.clog 2 N : ℝ) ^ 2 / (Nat.log 2 lam : ℝ) ^ 2 +
          (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1))
        (2 ^ 1200 * (N + Nat.log 2 lam ^ 12)) ∧
      ∀ (A : Adversary w N) (T : ℕ), 1 ≤ T → T ≤ 2 ^ w →
        Close (realExp M fuel A T) (idealExp Sim A T)
          ((T : ℝ) * ((N : ℝ) + 1) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹) :=
  Headline.Pub.hard_cut OptHT.comb_ht_xa
    ⟨OptShuffle.perfect_orp, OptShuffle.intersperse_multi, OptCompact.tight_compaction, OptShuffle.intersperse_rd,
      OptORAM.perfect_oram_960⟩
    w N lam hN hNw hlam hlam' htriv hw hL
