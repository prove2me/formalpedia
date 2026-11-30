-- Prove2me | solution 1 for GlobalTheory.ShortVal.Coeff.norm_coeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:01:05.02927+00:00
-- url     : https://prove2.me/submissions/4143552a-fbc3-4183-a55a-583929618a74

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HalvesFreeAndAdjoint
import Theorems.hex_62.hex_2b.Thm_GlobalTheory_ShortVal_Halves_nonempty_equiv_quot
import Theorems.hex_12.hex_0f.Thm_GlobalTheory_ShortVal_Halves_halves_free_and_adjoint
import Theorems.hex_58.hex_6b.Thm_GlobalTheory_ShortVal_Coeff_norm_of_pow
import Theorems.hex_49.hex_76.Thm_GlobalTheory_ShortVal_Coeff_absNorm_conj
import Theorems.hex_dc.hex_87.Thm_GlobalTheory_DatumInverseCharacter_half_prod
import Theorems.hex_c6.hex_26.Thm_GlobalTheory_DatumInverseCharacter_root_pow
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
noncomputable section
namespace GlobalTheory.ShortVal.Halves
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
end
end GlobalTheory.ShortVal.Halves
end
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.ShortVal.Coeff
private theorem norm_embedding_zpow_eq_one_of_pow_eq_one {F : Type} [Field F] (σ : F →+* ℂ) {z : F} {N : ℕ} (hN : N ≠ 0)
    (hz : z ^ N = 1) (k : ℤ) : ‖σ (z ^ k)‖ = 1 :=
  norm_of_pow σ hN (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hz, _root_.one_zpow])
private theorem norm_embedding_inv_character_eq_one {G K F : Type} [Group G] [Finite G] [Field K] [Field F]
    (ψ : G →* Kˣ) (f : K →+* F) (σ : F →+* ℂ) (k : G) : ‖σ (f (((ψ k)⁻¹ : Kˣ) : K))‖ = 1 :=
  norm_of_pow σ (Nat.card_pos (α := G)).ne' (by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, inv_pow, ← map_pow, pow_card_eq_one', map_one,
      inv_one, Units.val_one, map_one])
private theorem ideal_mul_map_bar_eq_span_pd_of_isLev {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
    {d : DeltaDat Xo c n} (hd : d.IsLev) :
    d.I * d.I.map (H.bar : 𝓞 E →+* 𝓞 E) = Ideal.span {(d.pd : 𝓞 E)} ∧ d.pd ≠ 0 := by
  obtain ⟨-, hM, -, hMb, -, -⟩ := hd
  refine ⟨GlobalTheory.DatumInverseCharacter.half_prod hM hMb, fun h0 => ?_⟩
  have h3 := d.l₂.three_le
  rw [hM, h0, mul_zero] at h3
  omega
private theorem finite_quotient_I_and_map_bar_of_isLev {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
    {d : DeltaDat Xo c n} (hd : d.IsLev) :
    Finite (𝓞 E ⧸ d.I) ∧ Finite (𝓞 E ⧸ d.I.map (H.bar : 𝓞 E →+* 𝓞 E)) := by
  obtain ⟨hp, hpd⟩ := ideal_mul_map_bar_eq_span_pd_of_isLev hd
  have hpd0 : (d.pd : 𝓞 E) ≠ 0 := by exact_mod_cast hpd
  have hne : ∀ K : Ideal (𝓞 E), (d.pd : 𝓞 E) ∈ K → K ≠ ⊥ := by
    intro K hK h0
    rw [h0, Ideal.mem_bot] at hK
    exact hpd0 hK
  have hpIJ : (d.pd : 𝓞 E) ∈ d.I * d.I.map (H.bar : 𝓞 E →+* 𝓞 E) := by
    rw [hp]; exact Ideal.mem_span_singleton_self _
  exact ⟨Ideal.finiteQuotientOfFreeOfNeBot _ (hne _ (Ideal.mul_le_left hpIJ)),
    Ideal.finiteQuotientOfFreeOfNeBot _ (hne _ (Ideal.mul_le_right hpIJ))⟩
private theorem finite_linearEquiv_laI_of_isLev {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
    {d : DeltaDat Xo c n} (hd : d.IsLev) : Finite (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) := by
  haveI := (finite_quotient_I_and_map_bar_of_isLev hd).1
  haveI := Dw.fin
  haveI := Dw.proj
  obtain ⟨eI⟩ := GlobalTheory.ShortVal.Halves.nonempty_equiv_quot d.I (Dw.p + Dw.q) Dw.rank
  haveI : Finite (LaI Xo c d) := Finite.of_equiv _ eI.toEquiv.symm
  exact Finite.of_injective (fun g : LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d => (g : LaI Xo c d → LaI Xo c d))
    (fun g g' h => LinearEquiv.ext (congrFun h))
private theorem card_laJ_eq_pd_pow_of_isLev {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
    {d : DeltaDat Xo c n} (hd : d.IsLev) :
    Nat.card (LaJ Xo c d) = d.pd ^ (fdeg E * (Dw.p + Dw.q)) := by
  haveI := (finite_quotient_I_and_map_bar_of_isLev hd).2
  haveI := Dw.fin
  haveI := Dw.proj
  obtain ⟨eJ⟩ := GlobalTheory.ShortVal.Halves.nonempty_equiv_quot (d.I.map (H.bar : 𝓞 E →+* 𝓞 E))
    (Dw.p + Dw.q) Dw.rank
  rw [Nat.card_congr eJ.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _),
    Fintype.card_fin, absNorm_conj H d.I d.pd (ideal_mul_map_bar_eq_span_pd_of_isLev hd).1, ← pow_mul]
private theorem norm_eF_ph_le_one_of_phiPin {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
    {d : DeltaDat Xo c n} (hd : d.IsLev)
    {ph : (Fin n → LaJ Xo c d) → c.F} {ψ : (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) →* c.Fˣ}
    {x₀ : Fin n → LaJ Xo c d} (hpin : d.PhiPin ph ψ x₀) (hn : Dw.p + Dw.q ≤ n)
    (σ : d.c₂.F →+* ℂ) (x : Fin n → LaJ Xo c d) : ‖σ (d.eF (ph x))‖ ≤ 1 := by
  classical
  haveI := finite_linearEquiv_laI_of_isLev hd
  obtain ⟨-, huniq, adj, -, hadj⟩ :=
    GlobalTheory.ShortVal.Halves.halves_free_and_adjoint E H Dw l Xo c n d hd
  obtain ⟨hph1, hph2, hph3, hph4, hph5, -⟩ := hpin
  by_cases h0 : ph x = 0
  · simp [h0]
  have hspan := hph2 x h0
  let y : Fin (Dw.p + Dw.q) → LaJ Xo c d := fun i => x ⟨i, lt_of_lt_of_le i.2 hn⟩
  let y₀ : Fin (Dw.p + Dw.q) → LaJ Xo c d := fun i => x₀ ⟨i, lt_of_lt_of_le i.2 hn⟩
  have hr : ∀ z : Fin n → LaJ Xo c d,
      Set.range (fun i : Fin (Dw.p + Dw.q) => z ⟨i, lt_of_lt_of_le i.2 hn⟩) =
        z '' {b | b.val < Dw.p + Dw.q} := by
    intro z
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, i.2, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
  have hy : Submodule.span (𝓞 E) (Set.range y) = ⊤ := by
    rw [show Set.range y = _ from hr x]; exact hspan
  have hy₀ : Submodule.span (𝓞 E) (Set.range y₀) = ⊤ := by
    rw [show Set.range y₀ = _ from hr x₀]; exact hph5
  obtain ⟨g, hg, -⟩ := huniq y₀ y hy₀ hy
  let x₁ : Fin n → LaJ Xo c d := fun b => if b.val < Dw.p + Dw.q then x₀ b else g.symm (x b)
  have hx₁ : ph x₁ = 1 := by
    rw [hph1 x₁ x₀ fun b hb => by simp [x₁, hb]]
    exact hph4
  have hgx : (fun b => g (x₁ b)) = x := by
    funext b
    by_cases hb : b.val < Dw.p + Dw.q
    · simpa [x₁, hb, y, y₀] using hg ⟨b, hb⟩
    · simp [x₁, hb]
  have h3 := hph3 (adj g) g ((hadj (adj g) g).mpr rfl) x₁
  rw [hgx, hx₁, _root_.mul_one] at h3
  rw [h3]
  exact (norm_embedding_inv_character_eq_one ψ (d.eF : c.F →+* d.c₂.F) σ (adj g)).le
end GlobalTheory.ShortVal.Coeff
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.ShortVal GlobalTheory.ShortVal.Coeff
namespace GlobalTheory.ShortVal.Coeff
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n), d.IsLev → 0 < d.pd → ∀ ph ψ x₀, d.PhiPin ph ψ x₀ → Dw.p + Dw.q ≤ n → ∀ (x0 : Fin n → Dw.La) (q : Fin n → LevQ Dw d.l₂) (σ : d.c₂.F →+* ℂ), ‖σ (d.w x0 q)‖ ≤ (d.pd : ℝ) ^ (fdeg E * (Dw.p + Dw.q) * n) := by
  classical
  intro E _ _ _ H Dw l Xo c n d hd hpd ph ψ x₀ hpin hn x0 q σ
  have hM : d.l₂.M = l.M * d.pd := hd.2.1
  have hph6 := hpin.2.2.2.2.2
  have hz1 : ∀ k : ℤ, ‖σ (d.eF (zetaM c ^ k))‖ = 1 := by
    intro k
    have hM0 : l.M ≠ 0 := by have := l.three_le; omega
    have hz : zetaM c ^ l.M = 1 := by
      unfold zetaM
      exact GlobalTheory.DatumInverseCharacter.root_pow c dvd_rfl
    rw [map_zpow₀]
    exact norm_embedding_zpow_eq_one_of_pow_eq_one σ hM0 (by rw [← map_pow, hz, map_one]) k
  have hζ : ∀ k : ℤ,
      ‖σ (((⟨zeta d.l₂.M', d.c₂.zeta_mem⟩ : d.c₂.F) ^ (d.l₂.M' / d.pd)) ^ k)‖ = 1 :=
    norm_embedding_zpow_eq_one_of_pow_eq_one σ hpd.ne'
      (GlobalTheory.DatumInverseCharacter.root_pow d.c₂ (by rw [hM]; exact dvd_mul_left _ _))
  haveI : Finite (LaJ Xo c d) :=
    Nat.finite_of_card_ne_zero (by rw [card_laJ_eq_pd_pow_of_isLev hd]; exact pow_ne_zero _ hpd.ne')
  haveI : Fintype (Fin n → LaJ Xo c d) := Fintype.ofFinite _
  simp only [DeltaDat.w, map_mul, norm_mul, hz1, _root_.one_mul]
  rw [hph6 q, finsum_eq_sum_of_fintype, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans ?_)
  · rw [map_mul, norm_mul, hζ, _root_.mul_one]
    exact norm_eF_ph_le_one_of_phiPin hd hpin hn σ x
  · rw [Finset.card_univ, nsmul_eq_mul, _root_.mul_one, ← Nat.card_eq_fintype_card, Nat.card_fun,
      card_laJ_eq_pd_pow_of_isLev hd, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, ← pow_mul]
    push_cast
    exact le_rfl
end GlobalTheory.ShortVal.Coeff
