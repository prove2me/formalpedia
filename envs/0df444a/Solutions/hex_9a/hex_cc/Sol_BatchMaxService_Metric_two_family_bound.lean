-- Prove2me | solution 1 for BatchMaxService.Metric.two_family_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:13.721281+00:00
-- url     : https://prove2.me/submissions/82611102-d14d-413e-9ba0-c864a8295c23

import Theorems.hex_24.hex_52.Thm_BatchMaxService_Metric_certificate_bound
import Theorems.hex_e9.hex_0b.Thm_BatchMaxService_Metric_opt_restrict_le

open BatchMaxService.Metric

theorem window_transfer {n : ℕ} [MetricSpace (Fin n)] (I J : RequestInput n)
    (hs : J.start = I.start) (ha : J.arrival = I.arrival) (hl : J.location = I.location) :
    ∀ (gs : List CertificateGroup) (first : Bool) (left : ℝ),
      WindowConditions I first left gs →
      (∀ g ∈ gs, ∀ r : ℕ, some r ∈ g.requests → r ∈ J.ids) →
      WindowConditions J first left gs := by
  have hga : groupArrival J = groupArrival I := by
    funext q; cases q <;> simp [groupArrival, ha]
  have hgl : groupLocation J = groupLocation I := by
    funext q; cases q <;> simp [groupLocation, hs, hl]
  intro gs
  induction gs with
  | nil => intro _ _ _ _; trivial
  | cons g rest ih =>
    intro first left h hmem
    obtain ⟨h1, h2, _, h4, h5, h6, h7, h8⟩ := h
    refine ⟨h1, h2, ?_, ?_, h5, h6, ?_, ?_⟩
    · intro q hq
      cases q with
      | none => trivial
      | some r => exact hmem g (by simp) r hq
    · rw [hga]; exact h4
    · rw [hgl]; exact h7
    · exact ih false g.right h8 (fun g' hg' r hr => hmem g' (by simp [hg']) r hr)

theorem solution {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n)
    (families : Bool → List CertificateGroup)
    (hw : ∀ b, ValidFamily I (families b)) (ALG : ENNReal)
    (α : ℝ) (hα : 0 ≤ α)
    (hALG : ALG ≤ ENNReal.ofReal α *
      ENNReal.ofReal (certificateSum (families false) + certificateSum (families true))) :
    ALG ≤ ENNReal.ofReal (4 * α) * OPT I := by
  classical
  have hfam : ∀ b, ENNReal.ofReal (certificateSum (families b)) ≤ 2 * OPT I := by
    intro b
    obtain ⟨hdisj, hwin⟩ := hw b
    -- requests of a valid family are real requests of I
    have hids : ∀ (gs : List CertificateGroup) (first : Bool) (left : ℝ),
        WindowConditions I first left gs → ∀ g ∈ gs, ∀ r : ℕ, some r ∈ g.requests → r ∈ I.ids := by
      intro gs
      induction gs with
      | nil => intro _ _ _ g hg; simp at hg
      | cons g rest ih =>
        intro first left h g' hg' r hr
        obtain ⟨_, _, h3, _, _, _, _, h8⟩ := h
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact h3 _ hr
        · exact ih false g.right h8 g' hg' r hr
    have hmemR : ∀ g ∈ families b, ∀ r : ℕ, some r ∈ g.requests → r ∈ realGroupIds (families b) := by
      intro g hg r hr
      unfold realGroupIds
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, id]
      exact ⟨g, hg, some r, hr, rfl⟩
    have hsub : realGroupIds (families b) ⊆ I.ids := by
      intro r hr
      unfold realGroupIds at hr
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, id] at hr
      obtain ⟨g, hg, q, hq, hqr⟩ := hr
      subst hqr
      exact hids _ true 0 hwin g hg _ hq
    set J : RequestInput n := ⟨I.start, realGroupIds (families b), I.arrival, I.location,
      fun q hq => I.arrival_nonneg q (hsub hq)⟩ with hJ
    have hwJ : ValidFamily J (families b) :=
      ⟨hdisj, window_transfer I J rfl rfl rfl _ true 0 hwin hmemR⟩
    have hc := (certificate_bound J (families b) hwJ rfl).2
    exact le_trans hc (by gcongr; exact opt_restrict_le I _ hsub)
  have hS0 := hfam false
  have hS1 := hfam true
  calc ALG ≤ ENNReal.ofReal α *
      ENNReal.ofReal (certificateSum (families false) + certificateSum (families true)) := hALG
    _ ≤ ENNReal.ofReal α * (ENNReal.ofReal (certificateSum (families false)) +
          ENNReal.ofReal (certificateSum (families true))) := by
        gcongr; exact ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal α * (2 * OPT I + 2 * OPT I) := by gcongr
    _ = ENNReal.ofReal (4 * α) * OPT I := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        rw [show ENNReal.ofReal 4 = 4 by norm_num]
        ring
