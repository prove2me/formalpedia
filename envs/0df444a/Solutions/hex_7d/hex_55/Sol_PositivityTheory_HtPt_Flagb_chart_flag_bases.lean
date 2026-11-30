-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.chart_flag_bases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:34.353385+00:00
-- url     : https://prove2.me/submissions/32997963-603b-47f6-b893-e3149aac5656

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
import Definitions.hex_f7.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbGeo
import Definitions.hex_4e.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChartMonNeZero
import Theorems.hex_b9.hex_62.Thm_PositivityTheory_HtPt_Flagb_prj_mem
import Theorems.hex_4e.hex_93.Thm_PositivityTheory_HtPt_Flagb_span_flag
import Theorems.hex_b2.hex_d9.Thm_PositivityTheory_HtPt_Flagb_li_flag
import Theorems.hex_b0.hex_e8.Thm_PositivityTheory_HtPt_Flagb_chart_le
import Theorems.hex_e8.hex_44.Thm_PositivityTheory_HtPt_Flagb_label_basis
import Theorems.hex_c3.hex_cf.Thm_PositivityTheory_HtPt_Flagb_omHT_comp
import Theorems.hex_2e.hex_00.Thm_PositivityTheory_HtPt_Flagb_diff_facts
import Theorems.hex_3f.hex_a9.Thm_PositivityTheory_HtPt_Flagb_off_facts
import Theorems.hex_cb.hex_f8.Thm_PositivityTheory_HtPt_Flagb_mem_htW
import Theorems.hex_4d.hex_fa.Thm_PositivityTheory_HtPt_Flagb_chartMon_ne_zero
import Theorems.hex_b7.hex_e7.Thm_PositivityTheory_HtPt_Flagb_rootIdx_left
import Theorems.hex_13.hex_55.Thm_PositivityTheory_HtPt_Flagb_rootIdx_right
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_93.hex_d2.Thm_PositivityTheory_HtPt_Flagb_shape_M
import Theorems.hex_38.hex_79.Thm_PositivityTheory_HtPt_Flagb_shape_alt
import Theorems.hex_3a.hex_67.Thm_PositivityTheory_HtPt_Flagb_tens_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime] (hpS : p ∈ S) (o : Type) [CommRing o] [Algebra o Ω] (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω)) (Dc : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)) (Fl : 𝔐.Flag) (xdeg : CMType H × Fin (D.p + D.q) → K → ℤ) (e : CMType H × Fin (D.p + D.q) → Ω) (τ : CMType H) (σ : E →+* Ω) (d : Ω), IsHTFamily 𝔐 p o Dc → HTFree 𝔐 p → Fl.RootLines xdeg e → (∀ a : 𝓞 E, σ (a : E) = 𝔐.emb (Sum.inl τ) a) → (∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, ∃ ds : chartRing o (mseg y) s.1, (ds : Ω) = d ∧ GeneratesDiff σ ds) → ∃ (wW : Fin D.p → Module.Dual Ω (Module.Dual Ω 𝔐.Li)) (wM : Fin D.q → Module.Dual Ω 𝔐.Li), ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, ∃ (bW : Module.Basis (Fin D.p) (chartRing o (mseg y) s.1) (Module.Dual (chartRing o (mseg y) s.1) ((Dc s).omHT (σ.comp (cmConj E).toRingHom)))) (bM : Module.Basis (Fin D.q) (chartRing o (mseg y) s.1) ((Dc s).omHT σ)), (∀ a : Fin D.p, ∃ cf : Fin D.p → Ω, (∀ a', a < a' → cf a' = 0) ∧ cf a = chartMon y s.1 (xdeg (τ, Fin.castAdd D.q a)) ∧ ∀ z : (Dc s).omHT (σ.comp (cmConj E).toRingHom), (bW a z).1 = ∑ a', cf a' * wW a' z.1) ∧ ∀ a : Fin D.q, ∃ cf : Fin D.q → Ω, (∀ a', a < a' → cf a' = 0) ∧ cf a = chartMon y s.1 (xdeg (τ, Fin.natAdd D.p a)) ∧ (bM a).1 = ∑ a', cf a' • wM a' := by
  intro E _ _ _ H D l Xo c O _ β Y S Ω _ K _ J _ y 𝔐 p hp hpS o _ _ ho Dc Fl xdeg e τ σ d hD hfree hroot hσ hdiff
  have he : ∀ r, e r ≠ 0 := fun r => (hroot r).1
  have hbb : ∀ a : 𝓞 E, H.bar (H.bar a) = a := fun a => by
    apply Subtype.ext
    show ((H.bar (H.bar a) : 𝓞 E) : E) = a
    rw [H.bar_eq, H.bar_eq, IsCMField.complexConj_apply_apply]
  have hσM : ∀ a : 𝓞 E, σ a = 𝔐.emb (.inr τ) (H.bar a) := fun a => by
    rw [hσ]
    show _ = 𝔐.emb (.inl τ) (H.bar (H.bar a))
    rw [hbb]
  have hσW : ∀ a : 𝓞 E, σ.comp (cmConj E).toRingHom a = 𝔐.emb (.inl τ) (H.bar a) := fun a => by
    rw [← hσ, H.bar_eq]; rfl
  obtain ⟨wM, hwM⟩ := shape_M (o := o) (r := D.q) (prj 𝔐 σ) (Fl.b (.inr τ)) (li_flag Fl _)
    (fun x => by have := prj_mem hσM x; rw [← span_flag Fl] at this; exact this)
    (fun a => e (τ, Fin.natAdd D.p a)) (fun a => he _)
  refine ⟨fun a => Module.Dual.eval Ω _ ((d * e (τ, Fin.castAdd D.q a)) • Fl.b (.inl τ) a), wM, fun t => ?_⟩
  obtain ⟨ds, rfl, hds⟩ := hdiff t
  have hd0 := (diff_facts hds).2.1
  have hm := fun r => chartMon_ne_zero t.2 (xdeg r)
  obtain ⟨nW, hnW⟩ := label_basis hpS ho hD hfree Fl t (.inl τ) _ hσW ds hd0
    (fun a : Fin D.p => chartMon y t.1 (xdeg (τ, Fin.castAdd D.q a)) * e (τ, Fin.castAdd D.q a))
    (fun a => mul_ne_zero (hm _) (he _))
    (fun q hq hz x => mem_htW hds (chart_le hp.out ho hq hz) _ hσ _ x)
    (fun q hq hz hf => ⟨(off_facts hds (chart_le hp.out ho hq hz) hz hf).1,
      fun x => (off_facts hds (chart_le hp.out ho hq hz) hz hf).2 _⟩)
    (fun q hq (a : Fin D.p) u hu => by
      have h1 := (hroot (τ, Fin.castAdd D.q a)).2 q trivial t.1 hq
      have h2 : HodgeCpt.rootSgn D (τ, Fin.castAdd D.q a) = 1 := if_pos a.2
      unfold HodgeCpt.Flag.rootLat at h1
      rw [rootIdx_left, h2] at h1
      have h3 := tens_gen _ q 1 (Or.inl rfl) u _ hu h1
      rw [zpow_one] at h3
      exact h3)
  obtain ⟨nM, hnM⟩ := label_basis hpS ho hD hfree Fl t (.inr τ) _ hσM 1 one_ne_zero
    (fun a : Fin D.q => (chartMon y t.1 (xdeg (τ, Fin.natAdd D.p a.rev)) * e (τ, Fin.natAdd D.p a.rev))⁻¹)
    (fun a => inv_ne_zero (mul_ne_zero (hm _) (he _)))
    (fun q hq hz x => by rw [one_smul]; rfl)
    (fun q hq hz hf => ⟨⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩,
      (off_facts hds (chart_le hp.out ho hq hz) hz hf).2⟩)
    (fun q hq (a : Fin D.q) u hu => by
      have h1 := (hroot (τ, Fin.natAdd D.p a.rev)).2 q trivial t.1 hq
      have h2 : HodgeCpt.rootSgn D (τ, Fin.natAdd D.p a.rev) = -1 := if_neg (by simp)
      unfold HodgeCpt.Flag.rootLat at h1
      rw [rootIdx_right, h2] at h1
      have h3 := tens_gen _ q (-1) (Or.inr rfl) u _ hu h1
      rw [zpow_neg_one] at h3
      have e1 : ∀ x : Ω, u / x⁻¹ = x / u⁻¹ := fun x => by rw [div_inv_eq_mul, div_inv_eq_mul, mul_comm]
      have e2 : ∀ x : Ω, x⁻¹ / u = u⁻¹ / x := fun x => by rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm]
      rw [e1, e2]
      exact ⟨h3.2, h3.1⟩)
  obtain ⟨bW, hbW⟩ := shape_alt (r := D.p) (Fl.b (.inl τ)) (fun a => ds * e (τ, Fin.castAdd D.q a))
    (fun a => mul_ne_zero hd0 (he _)) _ (fun a => chartMon y t.1 (xdeg (τ, Fin.castAdd D.q a))) (fun a => hm _) nW
    (fun i => ⟨(hnW i).1, (hnW i).2.trans (by rw [mul_left_comm])⟩)
  obtain ⟨bM, hbM⟩ := hwM _ _ (omHT_comp hD t hσM) (fun a => chartMon y t.1 (xdeg (τ, Fin.natAdd D.p a))) nM
    (fun i => ⟨(hnM i).1, (hnM i).2.trans (by rw [_root_.one_mul, inv_inv])⟩)
  exact ⟨bW, bM, hbW, hbM⟩
end PositivityTheory.HtPt.Flagb
