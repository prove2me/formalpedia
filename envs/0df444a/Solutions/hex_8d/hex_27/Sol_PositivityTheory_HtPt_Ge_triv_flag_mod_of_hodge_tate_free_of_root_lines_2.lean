-- Prove2me | solution 2 for PositivityTheory.HtPt.Ge.triv_flag_mod_of_hodge_tate_free_of_root_lines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:16:38.824487+00:00
-- url     : https://prove2.me/submissions/dc651ed0-2aac-4ddf-ba20-8f196772c1eb

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_2e.hex_a7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeTriv
import Definitions.hex_4e.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChartMonNeZero
import Definitions.hex_e1.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Famproj
import Definitions.hex_70.hex_9c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Hcptgen
import Definitions.hex_f5.hex_fc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinrankDualEqOfProjective
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
import Definitions.hex_19.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentIntegralAtPrimeInSStatement
import Definitions.hex_ab.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartRingMemAfterMonomialScalingStatement
import Definitions.hex_99.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeChartTransitionIntegralStatement
import Definitions.hex_cf.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CpElementDividesPrimeSqStatement
import Definitions.hex_b0.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldIntegersInIntegrallyClosedStatement
import Definitions.hex_ac.hex_2c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TrivFlagModOfHodgeTateFreeOfRootLines
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_b4.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_RegSec_val_injective
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_36.hex_81.Thm_GlobalTheory_T_chart_ring_mem_after_monomial_scaling
import Theorems.hex_ad.hex_4b.Thm_GlobalTheory_T_cp_element_divides_prime_sq
import Theorems.hex_51.hex_d6.Thm_GlobalTheory_T_hodge_chart_transition_integral
import Theorems.hex_ad.hex_ab.Thm_GlobalTheory_T_hodge_component_integral_at_prime_in_S
import Theorems.hex_1e.hex_27.Thm_GlobalTheory_T_number_field_integers_in_integrally_closed
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_2d.hex_30.Thm_PositivityTheory_HtPt_Famproj_family_proj
import Theorems.hex_7d.hex_55.Thm_PositivityTheory_HtPt_Flagb_chart_flag_bases
import Theorems.hex_50.hex_37.Thm_PositivityTheory_HtPt_Ga_q_surj
import Theorems.hex_db.hex_12.Thm_PositivityTheory_HtPt_Ge_chart_sequence
import Theorems.hex_8e.hex_26.Thm_PositivityTheory_HtPt_Ge_trivflag_charts
import Theorems.hex_d7.hex_c4.Thm_PositivityTheory_HtPt_Hcptgen_hcpt_generic
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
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
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge
namespace PositivityTheory.HtPt.Ge
theorem _root_.solution (hb : FarguesHodgeTate → PointHT)
    (hl : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime] (hpS : p ∈ S) (hpq : 0 < D.p + D.q) (o : Type) [CommRing o] [Algebra o Ω] (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω)), ∃ (Dc : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)), IsHTFamily 𝔐 p o Dc ∧ ∀ (s : {s : ∀ k, J k // mseg y s ≠ 0}) (κ : chartRing o (mseg y) s.1), PointHT → IsCp p (κ : Ω) → (Dc s).HasTestPoints κ) :
    FarguesHodgeTate → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime] (hpS : p ∈ S) (hpq : 0 < D.p + D.q) (o : Type) [CommRing o] [Algebra o Ω] (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω)) (Fl : 𝔐.Flag) (xdeg : CMType H × Fin (D.p + D.q) → K → ℤ) (e : CMType H × Fin (D.p + D.q) → Ω), HTFree 𝔐 p → Fl.RootLines xdeg e → ∀ τ : CMType H, Num.TrivFlagMod o ((p : o) ^ (𝔐.R p - 2)) y (D.p + D.q) (fun i => xdeg (τ, i)) := by
  intro hF E _ _ _ H D l Xo c O _ β Y S Ω _ K _ J _ y 𝔐 p _ hpS hpq o _ _ ho Fl xdeg e hfree hroot τ
  have hgen := Hcptgen.hcpt_generic E H D l Xo c O β Y S Ω K J y 𝔐 p hpS o ho
  haveI : CharZero Ω := hgen.1
  have hA := hgen.2.2.2.2.2.2
  obtain ⟨Dc, hfam, htest⟩ := hl E H D l Xo c O β Y S Ω K J y 𝔐 p hpS hpq o ho
  obtain ⟨hproj, hdiff, κ, hκ, hκA⟩ := Famproj.family_proj E H D l Xo c O β Y S Ω K J y 𝔐 p hpS hpq o ho Dc hfam hfree
  have hPHT : PointHT := hb hF
  have hR : 4 ≤ 𝔐.R p := 𝔐.R_ge p hpS
  have hc : ∀ x : E, cmConj E (cmConj E x) = x := fun x => by simp
  let σ : E →+* Ω := 𝔐.cst.comp (τ.1.codRestrict c.F (c.conj τ.1))
  have hσ : ∀ a : 𝓞 E, σ (a : E) = 𝔐.emb (Sum.inl τ) a := fun a => rfl
  obtain ⟨d, hd⟩ := hdiff σ
  obtain ⟨d', hd'⟩ := hdiff (σ.comp (cmConj E).toRingHom)
  obtain ⟨wW, wM, hb⟩ := Flagb.chart_flag_bases E H D l Xo c O β Y S Ω K J y 𝔐 p hpS o ho Dc Fl xdeg e τ σ d hfam hfree hroot hσ hd
  choose dd hdd using hd
  choose dd' hdd' using hd'
  choose bW bM hbW hbM using hb
  have hρe : ∀ s t, (Dc s).ρΩ = (Dc t).ρΩ ∧ (Dc s).e = (Dc t).e := by
    intro s t
    refine ⟨?_, hfam.e_eq s t⟩
    ext a w : 2
    rw [hfam.act s, hfam.act t]
  have hint : ∀ (s : {s : ∀ k, J k // mseg y s ≠ 0}) (σ' : E →+* Ω) (a : 𝓞 E), σ' (a : E) ∈ chartRing o (mseg y) s.1 := by
    intro s σ' a
    obtain ⟨hN, hIC, hFR, -⟩ := hA s.1 s.2
    obtain ⟨b, hb⟩ := GlobalTheory.T.number_field_integers_in_integrally_closed (chartRing o (mseg y) s.1) Ω E σ' a
    rw [← hb]; exact b.2
  have hcs : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, ∃ i, (Dc s).IsDualMap σ (dd s) (𝔐.R p - 2) i ∧ (Dc s).ExactMod σ (𝔐.R p - 2) i ∧ (∀ x, (Dc s).q σ x ∈ (Dc s).omHT σ) ∧ ∀ x ∈ (Dc s).om, ((p : Ω) ^ 2) • x ∈ (Dc s).om' := by
    intro s
    obtain ⟨hN, hIC, hFR, -⟩ := hA s.1 s.2
    let κs : chartRing o (mseg y) s.1 := ⟨κ, hκA s⟩
    have hk2 : κs ∣ (p : chartRing o (mseg y) s.1) ^ 2 := GlobalTheory.T.cp_element_divides_prime_sq (chartRing o (mseg y) s.1) Ω p κs hκ
    have hkR : κs * (p : chartRing o (mseg y) s.1) ^ (𝔐.R p - 2) ∣ (p : chartRing o (mseg y) s.1) ^ (𝔐.R p) := by
      have : (p : chartRing o (mseg y) s.1) ^ (𝔐.R p) = (p : chartRing o (mseg y) s.1) ^ 2 * (p : chartRing o (mseg y) s.1) ^ (𝔐.R p - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; exact mul_dvd_mul_right hk2 _
    have hcs := chart_sequence (chartRing o (mseg y) s.1) Ω E (cmConj E) hc p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li) (Dc s) κs (𝔐.R p - 2) hkR (htest s κs hPHT hκ) (hproj s).1
    obtain ⟨i, hi1, hi2⟩ := hcs.2 σ (dd s) (dd' s) (hdd s).2 (hdd' s).2 ((hproj s).2 σ) ((hproj s).2 _)
    have hq := Ga.q_surj (chartRing o (mseg y) s.1) Ω Subtype.val_injective E (cmConj E) hc p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li) (Dc s) κs σ (𝔐.R p - 2) (fun a => ⟨⟨_, hint s σ a⟩, rfl⟩) hkR hcs.1.2
    refine ⟨i, hi1, hi2, hq.1, ?_⟩
    intro x hx
    obtain ⟨r, hr⟩ := hk2
    have h1 := (Dc s).om'.smul_mem r (hcs.1.2 x hx)
    have h2 : r • κs • x = ((p : Ω) ^ 2) • x := by
      clear hgen hA hbW hbM hcs hq hi1 hi2 h1 htest hproj
      rw [smul_smul, mul_comm r, ← hr, ← algebraMap_smul Ω]
      simp
    rwa [h2] at h1
  choose i hi using hcs
  have hom : ∀ (s t : {s : ∀ k, J k // mseg y s ≠ 0}), ∀ x ∈ (Dc s).om, ∃ n : ℕ, (mseg y s.1 / mseg y t.1) ^ n • x ∈ (Dc t).om :=
    fun s t x hx => GlobalTheory.T.hodge_component_integral_at_prime_in_S E H D l Xo c O β Y S Ω K J y 𝔐 p hpS o ho Dc hfam s t x
      (fun q hs _ hz => (hfam.om_iff s x).1 hx q hs hz)
  have hh : ∀ (s t : {s : ∀ k, J k // mseg y s ≠ 0}) (x : Fin (D.p + D.q) → 𝓞 E), ∃ n : ℕ, ∃ w ∈ (Dc t).om, (mseg y s.1 / mseg y t.1) ^ n • ((Dc s).h x - (Dc t).h x) = ((p : Ω) ^ (𝔐.R p)) • w := by
    intro s t x
    have hp0 : ((p : Ω) ^ (𝔐.R p)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨n, hn⟩ := GlobalTheory.T.hodge_component_integral_at_prime_in_S E H D l Xo c O β Y S Ω K J y 𝔐 p hpS o ho Dc hfam s t (((p : Ω) ^ (𝔐.R p))⁻¹ • ((Dc s).h x - (Dc t).h x)) (by
      intro q hs ht hz
      obtain ⟨w, hw, he⟩ := hfam.glue s t q hs ht hz x
      rw [he, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul Ω, smul_smul, Nat.cast_pow, inv_mul_cancel₀ hp0, one_smul]
      exact hw)
    refine ⟨n, _, hn, ?_⟩
    rw [smul_comm ((p : Ω) ^ (𝔐.R p)) ((mseg y s.1 / mseg y t.1) ^ n), smul_smul ((p : Ω) ^ (𝔐.R p)) ((p : Ω) ^ (𝔐.R p))⁻¹, mul_inv_cancel₀ hp0, one_smul]
  have hovl1 := GlobalTheory.T.hodge_chart_transition_integral o Ω K J y E (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li) Dc hom hh (fun s t => (hρe s t).1) (fun s t a ha => GlobalTheory.T.chart_ring_mem_after_monomial_scaling o Ω K J y s.1 t.1 s.2 t.2 a ha)
  have hovl2 : ∀ (s t : {s : ∀ k, J k // mseg y s ≠ 0}) (σ' : E →+* Ω) x, ∃ n : ℕ, ∃ z ∈ (Dc t).omHT σ', (mseg y s.1 / mseg y t.1) ^ n • eigProj (Dc t).ρΩ σ' ((Dc s).h x - (Dc t).h x) = ((p : Ω) ^ (𝔐.R p - 2)) • z := by
    intro s t σ' x
    obtain ⟨n, w, hw, he⟩ := hh s t x
    refine ⟨n, eigProj (Dc t).ρΩ σ' (((p : Ω) ^ 2) • w), ⟨_, (hi t).2.2.2 w hw, rfl⟩, ?_⟩
    rw [← LinearMap.map_smul, he, ← LinearMap.map_smul, smul_smul, ← pow_add]
    congr 3
    omega
  exact trivflag_charts o Ω K J y E (cmConj E) hc p (𝔐.R p) (𝔐.R p - 2) D.p D.q (Module.Dual Ω 𝔐.Li) Dc σ d dd i bW bM wW wM (fun i => xdeg (τ, i)) (fun s => (hA s.1 s.2).2.2.1) hint (fun s => hdd s) hρe hovl1 hovl2 (fun s => ⟨(hi s).1, (hi s).2.1, (hi s).2.2.1⟩) (Nat.sub_le _ _) (fun s a => hbW s a) (fun s a => hbM s a)
end PositivityTheory.HtPt.Ge
