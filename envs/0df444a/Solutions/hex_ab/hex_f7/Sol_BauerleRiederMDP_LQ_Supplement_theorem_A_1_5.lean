-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_A_1_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:11:50.051805+00:00
-- url     : https://prove2.me/submissions/f18bbabd-2f86-45a4-9eaf-8a56e84339d7

import Mathlib
import Definitions.hex_03.hex_7b.Def_BauerleRiederMDP_LQ_Supplement_LsSet

open Filter Topology

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem A.1.5** (Bäuerle & Rieder, *Markov Decision Processes with Applications to Finance*
(2011), Theorem A.1.5, pp.349–350, PDF 355–356). Let `M` be compact and let `(v_n)` be a sequence of
upper semicontinuous functions `v_n : M → ℝ`. Moreover, there exists a sequence `(δ_n) ⊂ ℝ_+`
with `lim δ_n = 0` and `v_n(a) ≤ v_m(a) + δ_m` for `a ∈ M`, `n ≥ m`. Then the limit
`v_∞ := lim v_n` exists and `v_∞` is upper semicontinuous.
a) Let `A_n := {a ∈ M | v_n(a) = sup_{x ∈ M} v_n(x)}` for `n ∈ ℕ` and `n = ∞`. Then
`∅ ≠ LsA_n ⊂ A_∞`.
b) `lim_n sup_{a ∈ M} v_n(a) = sup_{a ∈ M} lim_n v_n(a) = sup_{a ∈ M} v_∞(a)`.

**Formalization Note.** `M` is a nonempty compact metric space (Appendix A.1, p.347; for empty `M`
every `A_n` is empty and `∅ ≠ LsA_n` fails, a boundary convention). The `v_n` are real, but the
limit may be `−∞` (e.g. `v_n ≡ −n`), so `v_∞`, the suprema and `A_∞` are taken in `EReal`.
`A_n` is written as the set of maximum points `{a | ∀ x, v_n(x) ≤ v_n(a)}`, which is
`{a | v_n(a) = sup v_n}`. `LsA_n` is `LsSet`. Part b)'s middle term `sup_a lim_n v_n(a)` is
`sup_a v_∞(a)` by the definition of `v_∞`, so one limit statement covers both equalities. -/
theorem solution {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    (v : ℕ → M → ℝ) (hv : ∀ n, UpperSemicontinuous (v n))
    (δ : ℕ → ℝ) (hδ_nonneg : ∀ n, 0 ≤ δ n) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hdec : ∀ a n m, m ≤ n → v n a ≤ v m a + δ m) :
    ∃ vinf : M → EReal,
      (∀ a, Tendsto (fun n => (v n a : EReal)) atTop (𝓝 (vinf a))) ∧
      UpperSemicontinuous vinf ∧
      (LsSet (fun n => {a | ∀ x, v n x ≤ v n a})).Nonempty ∧
      LsSet (fun n => {a | ∀ x, v n x ≤ v n a}) ⊆ {a | ∀ x, vinf x ≤ vinf a} ∧
      Tendsto (fun n => ⨆ a, (v n a : EReal)) atTop (𝓝 (⨆ a, vinf a)) := by
        set w : ℕ → M → EReal := fun m a => ((v m a + δ m : ℝ) : EReal) with hw_def
        have hw : ∀ m, UpperSemicontinuous (w m) := fun m =>
          (continuous_coe_real_ereal.comp (continuous_add_const (δ m))).comp_upperSemicontinuous (hv m)
            (fun s t h => EReal.coe_le_coe_iff.2 (by linarith))
        set vinf : M → EReal := fun a => ⨅ m, w m a with hvinf_def
        have hT : ∀ a, Tendsto (fun n => (v n a : EReal)) atTop (𝓝 (vinf a)) := by
          intro a
          rw [tendsto_order]
          refine ⟨fun c hc => ?_, fun c hc => ?_⟩
          · obtain ⟨r1, hcr1, hr1⟩ := EReal.lt_iff_exists_real_btwn.1 hc
            obtain ⟨r2, hr12, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hr1
            have hr12' : r1 < r2 := EReal.coe_lt_coe_iff.1 hr12
            have hev : ∀ᶠ n in atTop, δ n < r2 - r1 :=
              (tendsto_order.1 hδ_lim).2 _ (by linarith)
            filter_upwards [hev] with n hn
            have h1 : (r2 : EReal) < w n a := lt_of_lt_of_le hr2 (iInf_le _ n)
            have h2 : r2 < v n a + δ n := EReal.coe_lt_coe_iff.1 h1
            exact lt_trans hcr1 (EReal.coe_lt_coe_iff.2 (by linarith))
          · obtain ⟨m, hm⟩ := iInf_lt_iff.1 hc
            filter_upwards [eventually_ge_atTop m] with n hn
            exact lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (hdec a n m hn)) hm
        have hK : ∀ (F : Filter ℕ), F ≤ atTop → ∀ b : ℕ → M, ∀ a, MapClusterPt a F b → ∀ c,
            vinf a < c → ∃ᶠ n in F, (v n (b n) : EReal) < c := by
          intro F hF b a hab c hc
          obtain ⟨m, hm⟩ := iInf_lt_iff.1 hc
          have h1 : ∃ᶠ n in F, w m (b n) < c := hab.frequently (hw m a c hm)
          have h2 : ∀ᶠ n in F, m ≤ n := hF (eventually_ge_atTop m)
          refine (h1.and_eventually h2).mono fun n ⟨hn1, hn2⟩ => ?_
          exact lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (hdec (b n) n m hn2)) hn1
        have hmax : ∀ n, ∃ a, ∀ x, v n x ≤ v n a := by
          intro n
          obtain ⟨a, -, ha⟩ := UpperSemicontinuousOn.exists_isMaxOn Set.univ_nonempty isCompact_univ
            ((hv n).upperSemicontinuousOn Set.univ)
          exact ⟨a, fun x => by simpa using ha (Set.mem_univ x)⟩
        choose an han using hmax
        refine ⟨vinf, hT, upperSemicontinuous_iInf hw, ?_, ?_, ?_⟩
        · obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (map an atTop)
          exact ⟨a, an, han, ha⟩
        · intro a ⟨bn, hbn, hab⟩ x
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨c, hc1, hc2⟩ := exists_between hlt
          have h1 := hK atTop le_rfl bn a hab c hc1
          have h2 := (tendsto_order.1 (hT x)).1 c hc2
          obtain ⟨n, hn1, hn2⟩ := (h1.and_eventually h2).exists
          have : (v n x : EReal) ≤ v n (bn n) := EReal.coe_le_coe_iff.2 (hbn n x)
          exact absurd (lt_trans hn2 (lt_of_le_of_lt this hn1)) (lt_irrefl _)
        · have hs : ∀ n, (⨆ a, (v n a : EReal)) = v n (an n) := fun n =>
            le_antisymm (iSup_le fun x => EReal.coe_le_coe_iff.2 (han n x)) (le_iSup (fun a => (v n a : EReal)) (an n))
          rw [tendsto_order]
          refine ⟨fun c hc => ?_, fun c hc => ?_⟩
          · obtain ⟨a, ha⟩ := lt_iSup_iff.1 hc
            filter_upwards [(tendsto_order.1 (hT a)).1 c ha] with n hn
            exact lt_of_lt_of_le hn (le_iSup (fun a => (v n a : EReal)) a)
          · by_contra hne
            have hfr : ∃ᶠ n in atTop, ¬ ((⨆ a, (v n a : EReal)) < c) := not_eventually.1 hne
            have hNB : (atTop ⊓ 𝓟 {n | ¬ ((⨆ a, (v n a : EReal)) < c)}).NeBot := frequently_iff_neBot.1 hfr
            set F := atTop ⊓ 𝓟 {n | ¬ ((⨆ a, (v n a : EReal)) < c)} with hF
            obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (map an F)
            have h1 := hK F inf_le_left an a ha c (lt_of_le_of_lt (le_iSup vinf a) hc)
            have h2 : ∀ᶠ n in F, ¬ ((⨆ a, (v n a : EReal)) < c) := mem_inf_of_right (mem_principal_self _)
            obtain ⟨n, hn1, hn2⟩ := (h1.and_eventually h2).exists
            rw [hs n] at hn2
            exact hn2 hn1
