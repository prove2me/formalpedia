-- Prove2me | solution 1 for StrategicObfuscation.claim_threshold
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T15:04:04.5892+00:00
-- url     : https://prove2.me/submissions/06690043-fad1-4b73-933d-8c7e5c50edd5

import Mathlib
import Definitions.hex_db.hex_94.Def_StrategicObfuscation_IsDetection
import Definitions.hex_88.hex_f2.Def_StrategicObfuscation_IsEffort
import Definitions.hex_67.hex_88.Def_StrategicObfuscation_sigmaBarOne
import Definitions.hex_95.hex_ef.Def_StrategicObfuscation_sigmaBarTwo
import Theorems.hex_54.hex_05.Thm_StrategicObfuscation_effort_monotone

open Set StrategicObfuscation

private lemma sigmaBarOne_mem_Icc (E : ℝ → ℝ → ℝ) : sigmaBarOne E ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ {σ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Ico (0 : ℝ) σ, E 1 s = 0} := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    intro s hs
    linarith [hs.1, hs.2]
  have hne : {σ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Ico (0 : ℝ) σ, E 1 s = 0}.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove {σ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Ico (0 : ℝ) σ, E 1 s = 0} :=
    ⟨1, fun _ hx => hx.1.2⟩
  exact ⟨le_csSup hbdd h0, csSup_le hne (fun _ hx => hx.1.2)⟩

private lemma effort_eq_zero_of_lt_sigmaBarOne (E : ℝ → ℝ → ℝ)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < sigmaBarOne E) : E 1 σ = 0 := by
  have hne : {τ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Ico (0 : ℝ) τ, E 1 s = 0}.Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ hs => by linarith [hs.1, hs.2]⟩
  obtain ⟨τ, hτ, hστ⟩ := exists_lt_of_lt_csSup hne hσ
  exact hτ.2 σ ⟨hσ0, hστ⟩

private lemma gap_strictAntiOn {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hg : 0 < g) (hp1 : p ≤ 1)
    (hπ : IsDetection π) (hE : IsEffort π g E) (hpV : c < p * V) :
    StrictAntiOn (gap π V c p E) (Icc 0 1) := by
  have hmon := (effort_monotone hg hπ hE).2.2.2.1
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have he₁0 : 0 ≤ E 1 σ₁ := (hE 1 ⟨zero_le_one, le_rfl⟩ σ₁ hσ₁).1
  have he_le : E 1 σ₁ ≤ E 1 σ₂ := hmon 1 ⟨zero_le_one, le_rfl⟩ σ₁ hσ₁ σ₂ hσ₂ hlt
  have hanti : π σ₂ (E 1 σ₂) ≤ π σ₂ (E 1 σ₁) := hπ.anti_effort σ₂ hσ₂ (E 1 σ₁) (E 1 σ₂) he₁0 he_le
  have hsub : π σ₂ (E 1 σ₁) - π σ₁ (E 1 σ₁) ≤ π σ₂ 0 - π σ₁ 0 := by
    rcases eq_or_lt_of_le he₁0 with hzero | hpos
    · rw [← hzero]
    · exact hπ.submodular σ₁ hσ₁ σ₂ hσ₂ hlt 0 (E 1 σ₁) le_rfl hpos
  have hdiff : π σ₂ (E 1 σ₂) - π σ₁ (E 1 σ₁) ≤ π σ₂ 0 - π σ₁ 0 := by linarith
  have hstrict : π σ₁ 0 < π σ₂ 0 := hπ.strictMono_zero σ₁ hσ₁ σ₂ hσ₂ hlt
  have h1 : (1 - p) * c * (π σ₂ (E 1 σ₂) - π σ₁ (E 1 σ₁)) ≤
      (1 - p) * c * (π σ₂ 0 - π σ₁ 0) :=
    mul_le_mul_of_nonneg_left hdiff (mul_nonneg (sub_nonneg.mpr hp1) hc.le)
  have h2 : (1 - p) * c * (π σ₂ 0 - π σ₁ 0) < p * (V - c) * (π σ₂ 0 - π σ₁ 0) :=
    mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hstrict)
  unfold gap
  linarith

private lemma gap_continuousOn {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hE : IsEffort π g E)
    (hEc : ContinuousOn (E 1) (Icc 0 1))
    (hπc : ContinuousOn (Function.uncurry π) (Icc 0 1 ×ˢ Ici 0)) :
    ContinuousOn (gap π V c p E) (Icc 0 1) := by
  have hπ0 : ContinuousOn (fun σ => π σ 0) (Icc 0 1) := by
    have hcomp : ContinuousOn (Function.uncurry π ∘ fun σ => (σ, (0 : ℝ))) (Icc 0 1) :=
      hπc.comp (continuousOn_id.prodMk continuousOn_const) (fun σ hσ => ⟨hσ, (le_rfl : (0 : ℝ) ≤ 0)⟩)
    exact hcomp
  have hπe : ContinuousOn (fun σ => π σ (E 1 σ)) (Icc 0 1) := by
    have hcomp : ContinuousOn (Function.uncurry π ∘ fun σ => (σ, E 1 σ)) (Icc 0 1) :=
      hπc.comp (continuousOn_id.prodMk hEc)
        (fun σ hσ => ⟨hσ, (hE 1 ⟨zero_le_one, le_rfl⟩ σ hσ).1⟩)
    exact hcomp
  unfold gap
  exact (((continuousOn_const.sub hπ0).mul continuousOn_const).mul continuousOn_const).sub
    (((continuousOn_const.sub hπe).mul continuousOn_const).mul continuousOn_const)

private lemma effort_sigmaBarOne_eq_zero {E : ℝ → ℝ → ℝ}
    (hE10 : E 1 0 = 0) (hEc : ContinuousOn (E 1) (Icc 0 1)) :
    E 1 (sigmaBarOne E) = 0 := by
  have hmem := sigmaBarOne_mem_Icc E
  rcases eq_or_lt_of_le hmem.1 with h0 | hpos
  · rw [← h0, hE10]
  · have htend : Filter.Tendsto (E 1) (nhdsWithin (sigmaBarOne E) (Ico 0 (sigmaBarOne E)))
        (nhds (E 1 (sigmaBarOne E))) :=
      (hEc (sigmaBarOne E) hmem).mono (fun x hx => ⟨hx.1, hx.2.le.trans hmem.2⟩)
    have htend0 : Filter.Tendsto (E 1) (nhdsWithin (sigmaBarOne E) (Ico 0 (sigmaBarOne E)))
        (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (effort_eq_zero_of_lt_sigmaBarOne E hx.1 hx.2).symm
    have : (nhdsWithin (sigmaBarOne E) (Ico 0 (sigmaBarOne E))).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hpos.ne]
      exact ⟨hpos.le, le_rfl⟩
    exact tendsto_nhds_unique htend htend0

private lemma sigmaBarTwo_props {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hg : 0 < g) (hp1 : p ≤ 1)
    (hπ : IsDetection π) (hE : IsEffort π g E) (hpV : c < p * V)
    (hp_lt : p < 1) (hE11 : 0 < E 1 1) (hE10 : E 1 0 = 0)
    (hEc : ContinuousOn (E 1) (Icc 0 1))
    (hπc : ContinuousOn (Function.uncurry π) (Icc 0 1 ×ˢ Ici 0)) :
    sigmaBarOne E < sigmaBarTwo π V c p E ∧
    sigmaBarTwo π V c p E < 1 ∧
    gap π V c p E (sigmaBarTwo π V c p E) = 0 ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, 0 < gap π V c p E σ ↔ σ < sigmaBarTwo π V c p E) := by
  have hanti := gap_strictAntiOn hc hg hp1 hπ hE hpV
  have hcont : ContinuousOn (gap π V c p E) (Icc 0 1) := gap_continuousOn hE hEc hπc
  have hs1_mem := sigmaBarOne_mem_Icc E
  have hEs1 : E 1 (sigmaBarOne E) = 0 := effort_sigmaBarOne_eq_zero hE10 hEc
  have hs1_lt1 : sigmaBarOne E < 1 := by
    refine lt_of_le_of_ne hs1_mem.2 ?_
    intro heq
    rw [heq] at hEs1
    linarith
  have hgap_s1 : 0 < gap π V c p E (sigmaBarOne E) := by
    unfold gap
    rw [hEs1]
    have hπlt : π (sigmaBarOne E) 0 < 1 := by
      rw [← hπ.one_zero]
      exact hπ.strictMono_zero (sigmaBarOne E) hs1_mem 1 ⟨zero_le_one, le_rfl⟩ hs1_lt1
    have : (1 - π (sigmaBarOne E) 0) * p * (V - c) - (1 - π (sigmaBarOne E) 0) * (1 - p) * c =
        (1 - π (sigmaBarOne E) 0) * (p * V - c) := by ring
    rw [this]
    exact mul_pos (sub_pos.mpr hπlt) (sub_pos.mpr hpV)
  have hgap_1 : gap π V c p E 1 < 0 := by
    have hbr := (hE 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩).2 0 le_rfl
    rw [hπ.one_zero] at hbr
    have hπ1e_lt : π 1 (E 1 1) < 1 := by
      have : E 1 1 ≤ g * (1 - π 1 (E 1 1)) := by linarith
      nlinarith
    unfold gap
    rw [hπ.one_zero]
    have : (1 - 1) * p * (V - c) - (1 - π 1 (E 1 1)) * (1 - p) * c =
        -((1 - π 1 (E 1 1)) * (1 - p) * c) := by ring
    rw [this]
    have hpos : 0 < (1 - π 1 (E 1 1)) * (1 - p) * c :=
      mul_pos (mul_pos (sub_pos.mpr hπ1e_lt) (sub_pos.mpr hp_lt)) hc
    linarith
  have hsub : Icc (sigmaBarOne E) 1 ⊆ Icc (0 : ℝ) 1 :=
    fun x hx => ⟨hs1_mem.1.trans hx.1, hx.2⟩
  have hzero_mem : (0 : ℝ) ∈ gap π V c p E '' Icc (sigmaBarOne E) 1 :=
    intermediate_value_Icc' hs1_lt1.le (hcont.mono hsub) ⟨hgap_1.le, hgap_s1.le⟩
  obtain ⟨r, hr_mem, hr_gap⟩ := hzero_mem
  have hr_Icc : r ∈ Icc (0 : ℝ) 1 := hsub hr_mem
  have hs1_lt_r : sigmaBarOne E < r := by
    refine lt_of_le_of_ne hr_mem.1 ?_
    intro heq
    rw [← heq] at hr_gap
    linarith
  have hr_lt_1 : r < 1 := by
    refine lt_of_le_of_ne hr_mem.2 ?_
    intro heq
    rw [heq] at hr_gap
    linarith
  have hiff : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < gap π V c p E σ ↔ σ < r := by
    intro σ hσ
    constructor
    · intro hpos
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · linarith [hanti hr_Icc hσ hlt]
    · intro hlt
      have := hanti hσ hr_Icc hlt
      linarith
  have hset : {σ ∈ Icc (0 : ℝ) 1 | 0 < gap π V c p E σ} = Ico 0 r := by
    ext σ
    simp only [mem_ofPred_eq, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨hσ, hpos⟩
      exact ⟨hσ.1, (hiff σ hσ).mp hpos⟩
    · rintro ⟨h0, hlt⟩
      have hσ : σ ∈ Icc (0 : ℝ) 1 := ⟨h0, hlt.le.trans hr_lt_1.le⟩
      exact ⟨hσ, (hiff σ hσ).mpr hlt⟩
  have hs2_eq : sigmaBarTwo π V c p E = r := by
    unfold sigmaBarTwo
    rw [hset]
    have hr0 : 0 < r := hs1_mem.1.trans_lt hs1_lt_r
    refine le_antisymm (csSup_le ⟨0, le_rfl, hr0⟩ (fun _ hx => hx.2.le)) ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hbdd : BddAbove (Ico (0 : ℝ) r) := ⟨r, fun _ hx => hx.2.le⟩
    have hmem : max 0 (r - ε / 2) ∈ Ico (0 : ℝ) r :=
      ⟨le_max_left _ _, max_lt hr0 (by linarith)⟩
    have hle := le_csSup hbdd hmem
    linarith [le_max_right (0 : ℝ) (r - ε / 2)]
  rw [hs2_eq]
  exact ⟨hs1_lt_r, hr_lt_1, hr_gap, hiff⟩

theorem solution {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g) (hp1 : p ≤ 1)
    (hπ : IsDetection π) (hE : IsEffort π g E) (hpV : c < p * V) :
    StrictAntiOn (gap π V c p E) (Icc 0 1) ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, σ < sigmaBarOne E → 0 < gap π V c p E σ) ∧
    (p < 1 → 0 < E 1 1 → E 1 0 = 0 → ContinuousOn (E 1) (Icc 0 1) →
      ContinuousOn (Function.uncurry π) (Icc 0 1 ×ˢ Ici 0) →
      (sigmaBarOne E < sigmaBarTwo π V c p E ∧ sigmaBarTwo π V c p E < 1 ∧
        gap π V c p E (sigmaBarTwo π V c p E) = 0 ∧
        (∀ σ ∈ Icc (0 : ℝ) 1, 0 < gap π V c p E σ ↔ σ < sigmaBarTwo π V c p E)) ∧
      (∀ p' : ℝ, p < p' → p' ≤ 1 → sigmaBarTwo π V c p E < sigmaBarTwo π V c p' E) ∧
      (∀ (g' : ℝ) (E' : ℝ → ℝ → ℝ), g < g' → IsEffort π g' E' → E' 1 0 = 0 →
        ContinuousOn (E' 1) (Icc 0 1) →
        (∀ σ ∈ Icc (0 : ℝ) 1, ∀ e, 0 < e → DifferentiableAt ℝ (π σ) e) →
        sigmaBarTwo π V c p E' < sigmaBarTwo π V c p E)) := by
  refine ⟨gap_strictAntiOn hc hg hp1 hπ hE hpV, ?_, ?_⟩
  · intro σ hσ hlt
    have hE0 : E 1 σ = 0 := effort_eq_zero_of_lt_sigmaBarOne E hσ.1 hlt
    have hs1_le : sigmaBarOne E ≤ 1 := (sigmaBarOne_mem_Icc E).2
    have hσ_lt1 : σ < 1 := hlt.trans_le hs1_le
    have hπlt : π σ 0 < 1 := by
      rw [← hπ.one_zero]
      exact hπ.strictMono_zero σ hσ 1 ⟨zero_le_one, le_rfl⟩ hσ_lt1
    unfold gap
    rw [hE0]
    have : (1 - π σ 0) * p * (V - c) - (1 - π σ 0) * (1 - p) * c =
        (1 - π σ 0) * (p * V - c) := by ring
    rw [this]
    exact mul_pos (sub_pos.mpr hπlt) (sub_pos.mpr hpV)
  · intro hp_lt hE11 hE10 hEc hπc
    have hprops := sigmaBarTwo_props hc hg hp1 hπ hE hpV hp_lt hE11 hE10 hEc hπc
    obtain ⟨hs1_lt_s2, hs2_lt1, hgap_s2, hiff_s2⟩ := hprops
    set r := sigmaBarTwo π V c p E
    have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨(sigmaBarOne_mem_Icc E).1.trans hs1_lt_s2.le, hs2_lt1.le⟩
    refine ⟨⟨hs1_lt_s2, hs2_lt1, hgap_s2, hiff_s2⟩, ?_, ?_⟩
    · intro p' hpp' hp'1
      have hgap_p'_pos : 0 < gap π V c p' E r := by
        have hπr0 : π r 0 < 1 := by
          rw [← hπ.one_zero]
          exact hπ.strictMono_zero r hr_Icc 1 ⟨zero_le_one, le_rfl⟩ hs2_lt1
        have hπre : π r (E 1 r) ≤ 1 :=
          (hπ.mem_Icc r hr_Icc (E 1 r) (hE 1 ⟨zero_le_one, le_rfl⟩ r hr_Icc).1).2
        have hdiff : gap π V c p' E r - gap π V c p E r =
            (p' - p) * ((1 - π r 0) * (V - c) + (1 - π r (E 1 r)) * c) := by
          unfold gap; ring
        have hterm1 : 0 < (1 - π r 0) * (V - c) :=
          mul_pos (sub_pos.mpr hπr0) (sub_pos.mpr hcV)
        have hterm2 : 0 ≤ (1 - π r (E 1 r)) * c :=
          mul_nonneg (sub_nonneg.mpr hπre) hc.le
        have hpos : 0 < (p' - p) * ((1 - π r 0) * (V - c) + (1 - π r (E 1 r)) * c) :=
          mul_pos (sub_pos.mpr hpp') (by linarith)
        linarith
      have hcont' : ContinuousOn (gap π V c p' E) (Icc 0 1) := gap_continuousOn hE hEc hπc
      have htend : Filter.Tendsto (gap π V c p' E) (nhdsWithin r (Ioc r 1))
          (nhds (gap π V c p' E r)) :=
        (hcont' r hr_Icc).mono (fun x hx => ⟨hr_Icc.1.trans hx.1.le, hx.2⟩)
      have hev : ∀ᶠ x in nhdsWithin r (Ioc r 1), 0 < gap π V c p' E x :=
        htend.eventually (Ioi_mem_nhds hgap_p'_pos)
      have : (nhdsWithin r (Ioc r 1)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hs2_lt1.ne]
        exact ⟨le_rfl, hs2_lt1.le⟩
      obtain ⟨σ', hσ'_pos, hσ'_mem⟩ := (hev.and self_mem_nhdsWithin).exists
      have hσ'_Icc : σ' ∈ Icc (0 : ℝ) 1 := ⟨hr_Icc.1.trans hσ'_mem.1.le, hσ'_mem.2⟩
      have hbdd : BddAbove {σ ∈ Icc (0 : ℝ) 1 | 0 < gap π V c p' E σ} :=
        ⟨1, fun _ hx => hx.1.2⟩
      have hle : σ' ≤ sigmaBarTwo π V c p' E := le_csSup hbdd ⟨hσ'_Icc, hσ'_pos⟩
      exact hσ'_mem.1.trans_le hle
    · intro g' E' hgg' hE' hE'10 hE'c hdiff
      have hg' : 0 < g' := hg.trans hgg'
      have hmon_g := (effort_monotone hg hπ hE).2.2.2.2
      have hE'11 : 0 < E' 1 1 := by
        have hle := hmon_g g g' hg.le hgg' 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
          (E 1 1) (E' 1 1) (hE 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩)
          (hE' 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩)
        linarith
      have hprops' := sigmaBarTwo_props hc hg' hp1 hπ hE' hpV hp_lt hE'11 hE'10 hE'c hπc
      have hEr_pos : 0 < E 1 r := by
        have he0 : 0 ≤ E 1 r := (hE 1 ⟨zero_le_one, le_rfl⟩ r hr_Icc).1
        refine lt_of_le_of_ne he0 ?_
        intro heq
        have hmem_s1 : r ∈ {σ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Ico (0 : ℝ) σ, E 1 s = 0} := by
          refine ⟨hr_Icc, fun s hs => ?_⟩
          have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hr_Icc.2⟩
          have hle := (effort_monotone hg hπ hE).2.2.2.1 1 ⟨zero_le_one, le_rfl⟩ s hs_Icc r hr_Icc hs.2
          have hge := (hE 1 ⟨zero_le_one, le_rfl⟩ s hs_Icc).1
          linarith
        have hbdd : BddAbove {σ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Ico (0 : ℝ) σ, E 1 s = 0} :=
          ⟨1, fun _ hx => hx.1.2⟩
        have hr_le : r ≤ sigmaBarOne E := le_csSup hbdd hmem_s1
        linarith
      have hEr_le : E 1 r ≤ E' 1 r :=
        hmon_g g g' hg.le hgg' 1 ⟨zero_le_one, le_rfl⟩ r hr_Icc (E 1 r) (E' 1 r)
          (hE 1 ⟨zero_le_one, le_rfl⟩ r hr_Icc) (hE' 1 ⟨zero_le_one, le_rfl⟩ r hr_Icc)
      have hEr_ne : E 1 r ≠ E' 1 r := by
        intro heq
        have hπd : DifferentiableAt ℝ (π r) (E 1 r) := hdiff r hr_Icc (E 1 r) hEr_pos
        have hmax1 : IsLocalMax (fun x => 1 * g * (1 - π r x) - x) (E 1 r) := by
          filter_upwards [Ioi_mem_nhds hEr_pos] with x hx
          exact (hE 1 ⟨zero_le_one, le_rfl⟩ r hr_Icc).2 x (le_of_lt hx)
        have hmax2 : IsLocalMax (fun x => 1 * g' * (1 - π r x) - x) (E 1 r) := by
          filter_upwards [Ioi_mem_nhds hEr_pos] with x hx
          have hbr' := (hE' 1 ⟨zero_le_one, le_rfl⟩ r hr_Icc).2 x (le_of_lt hx)
          rwa [← heq] at hbr'
        have hd1 : HasDerivAt (fun x => 1 * g * (1 - π r x) - x)
            (1 * g * (0 - deriv (π r) (E 1 r)) - 1) (E 1 r) :=
          (((hasDerivAt_const (E 1 r) (1 : ℝ)).sub hπd.hasDerivAt).const_mul (1 * g)).sub
            (hasDerivAt_id (E 1 r))
        have hd2 : HasDerivAt (fun x => 1 * g' * (1 - π r x) - x)
            (1 * g' * (0 - deriv (π r) (E 1 r)) - 1) (E 1 r) :=
          (((hasDerivAt_const (E 1 r) (1 : ℝ)).sub hπd.hasDerivAt).const_mul (1 * g')).sub
            (hasDerivAt_id (E 1 r))
        have hz1 : 1 * g * (0 - deriv (π r) (E 1 r)) - 1 = 0 := by
          rw [← hd1.deriv]; exact hmax1.deriv_eq_zero
        have hz2 : 1 * g' * (0 - deriv (π r) (E 1 r)) - 1 = 0 := by
          rw [← hd2.deriv]; exact hmax2.deriv_eq_zero
        have hderiv_neg : deriv (π r) (E 1 r) < 0 := by nlinarith
        nlinarith
      have hEr_lt : E 1 r < E' 1 r := lt_of_le_of_ne hEr_le hEr_ne
      have hπ_lt : π r (E' 1 r) < π r (E 1 r) := by
        have hbr' := (hE' 1 ⟨zero_le_one, le_rfl⟩ r hr_Icc).2 (E 1 r) hEr_pos.le
        nlinarith
      have hgap'_neg : gap π V c p E' r < 0 := by
        have hdiff_gap : gap π V c p E' r - gap π V c p E r =
            (π r (E' 1 r) - π r (E 1 r)) * (1 - p) * c := by
          unfold gap; ring
        have hneg : (π r (E' 1 r) - π r (E 1 r)) * (1 - p) * c < 0 := by
          have hpos : 0 < (1 - p) * c := mul_pos (sub_pos.mpr hp_lt) hc
          nlinarith
        linarith
      have hnot : ¬ (r < sigmaBarTwo π V c p E') := by
        intro hlt
        have := (hprops'.2.2.2 r hr_Icc).mpr hlt
        linarith
      have hne_r : sigmaBarTwo π V c p E' ≠ r := by
        intro heq
        have := hprops'.2.2.1
        rw [heq] at this
        linarith
      exact lt_of_le_of_ne (not_lt.mp hnot) hne_r
