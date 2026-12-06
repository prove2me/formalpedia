-- Prove2me | solution 1 for GlobalTheory.MomT.PtMoments.ptMom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:48:13.049983+00:00
-- url     : https://prove2.me/submissions/2b051e1c-5848-47f5-8cc0-860f3b60108e

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRational
import Definitions.hex_93.hex_27.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MonomialEqSumJet
import Definitions.hex_c0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExistsStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsLocallyConstantToZModPow
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_7d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespondStatement
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Theorems.hex_8c.hex_b4.Thm_GlobalTheory_InducedType_restrict_K
import Theorems.hex_9c.hex_bf.Thm_GlobalTheory_MomT_CocInt_cocycle_integral
import Theorems.hex_de.hex_10.Thm_GlobalTheory_MomT_Heis_calculus
import Theorems.hex_67.hex_f6.Thm_GlobalTheory_MomT_PtMoments_Hf_pu
import Theorems.hex_e4.hex_b2.Thm_GlobalTheory_MomT_PtMoments_alV_eq
import Theorems.hex_de.hex_96.Thm_GlobalTheory_MomT_PtMoments_al_unit
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_MomT_PtMoments_brk_per
import Theorems.hex_93.hex_cf.Thm_GlobalTheory_MomT_PtMoments_clo_push
import Theorems.hex_76.hex_58.Thm_GlobalTheory_MomT_PtMoments_coc_int
import Theorems.hex_cc.hex_24.Thm_GlobalTheory_MomT_PtMoments_continuous_pairN
import Theorems.hex_37.hex_53.Thm_GlobalTheory_MomT_PtMoments_exists_cont
import Theorems.hex_62.hex_dd.Thm_GlobalTheory_MomT_PtMoments_exists_pt
import Theorems.hex_6c.hex_31.Thm_GlobalTheory_MomT_PtMoments_jetC_pu
import Theorems.hex_cc.hex_28.Thm_GlobalTheory_MomT_PtMoments_lamC_fact
import Theorems.hex_e5.hex_93.Thm_GlobalTheory_MomT_PtMoments_lamC_mul
import Theorems.hex_3e.hex_c1.Thm_GlobalTheory_MomT_PtMoments_lamC_prod
import Theorems.hex_6f.hex_7e.Thm_GlobalTheory_MomT_PtMoments_mat_sum
import Theorems.hex_df.hex_49.Thm_GlobalTheory_MomT_PtMoments_norm_sq_le
import Theorems.hex_f4.hex_a8.Thm_GlobalTheory_MomT_PtMoments_pairN_nat
import Theorems.hex_0c.hex_c4.Thm_GlobalTheory_MomT_PtMoments_ptTab_eq
import Theorems.hex_0e.hex_a1.Thm_GlobalTheory_MomT_PtMoments_pu_emb
import Theorems.hex_2b.hex_d7.Thm_GlobalTheory_MomT_PtMoments_pu_emb_smul
import Theorems.hex_51.hex_63.Thm_GlobalTheory_MomT_PtMoments_pu_mem
import Theorems.hex_50.hex_e9.Thm_GlobalTheory_MomT_PtMoments_q_eq_coc
import Theorems.hex_b8.hex_52.Thm_GlobalTheory_MomT_PtMoments_ren_inj
import Theorems.hex_fd.hex_69.Thm_GlobalTheory_MomT_PtMoments_wPh_eq
import Theorems.hex_7d.hex_22.Thm_GlobalTheory_MomT_Riemann_riemann_sums
import Theorems.hex_09.hex_fb.Thm_GlobalTheory_MomT_SplitK_splitk
import Theorems.hex_5e.hex_e4.Thm_GlobalTheory_MomT_clo_congr
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_MomT_clo_mul
import Theorems.hex_13.hex_f6.Thm_GlobalTheory_MonoJet_monomial_eq_sum_jet
import Theorems.hex_00.hex_ce.Thm_GlobalTheory_T_admissible_lattice_basis_exists
import Theorems.hex_80.hex_47.Thm_GlobalTheory_T_fieldIso_lattices_form_taylor_correspond
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.PtMoments
section Tr
variable {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
  (cD : D.what₂.Tau → ℂ) {a b : ℕ}
variable {s} (hs : s.Ok)
include hs
theorem Wx_Wx {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
    (Y t : HomE X.E a b) (n : ℤ) (hn : coc (ambOf s B χ cD) Y Y = n) :
    Wx (ambOf s B χ cD) Y (Wx (ambOf s B χ cD) t ((ambOf s B χ cD).e a b N N')) = fun z =>
      alV (ambOf s B χ cD).d (ambOf s B χ cD).sc (emb (ambOf s B χ cD) t) *
        TaylorLogMetric.Wop D (TaylorLogMetric.tor0 D cc δ) p (pu s (emb (ambOf s B χ cD) Y))
          (TaylorLogMetric.U D (TaylorLogMetric.tor0 D cc δ) (pu s (emb (ambOf s B χ cD) t)) (B.eNat χ a b (s.lat N) (s.lat N'))) (pu s z) := by
  funext z
  have h1 : TaylorLogMetric.wPh D (TaylorLogMetric.tor0 D cc δ) p (pu s (emb (ambOf s B χ cD) Y)) =
      alV (ambOf s B χ cD).d (ambOf s B χ cD).sc (emb (ambOf s B χ cD) Y) := by
    rw [wPh_eq _ hp _ n, alV_eq, hn]
    rw [TaylorLogMetric.qH, Hf_pu B χ cD hs, ← hn, ← q_eq_coc]; rfl
  have h2 : ∀ z w : VCx X.Tau a b, pu s z + pu s w = pu s (z + w) := fun _ _ => rfl
  have h3 : ∀ z : VCx X.Tau a b, (ambOf s B χ cD).e a b N N' z = B.eNat χ a b (s.lat N) (s.lat N') (pu s z) := fun _ => rfl
  simp only [TaylorLogMetric.Wop, TaylorLogMetric.U, Wx, opU, h1, h2, h3, Hf_pu B χ cD hs]
  ring
end Tr
end GlobalTheory.MomT.PtMoments
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.PtMoments
variable {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
variable {D : D7} {X : Fields} {s : Seam D X} {a b : ℕ}
theorem solution : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (p : ℕ) [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : X.K →+* ℂ_[p]) (Ω : ℂ_[p]) (ϖ : 𝓞 X.E) (a b : ℕ), X.Ok → s.Ok → TaylorLogMetric.IsCurveIdeal D cc → p ≠ 2 → Nat.Coprime (Ideal.absNorm cc) p → (∀ k, TaylorLogMetric.lamC lam (s.σ₀ k) = ι k) → (∀ τ, cD τ ∈ TaylorLogMetric.Qbar) → (ϖ : X.E) ∈ X.Kq → ϖ * X.conjO ϖ = (p : 𝓞 X.E) → IsCoprime ϖ (X.conjO ϖ) → (∀ τ, ‖ι (X.emb τ (ϖ : X.E))‖ < 1) → Even a → Even b → (ambOf s B χ cD).LaHyp a b ∅ → (ambOf s B χ cD).ESmooth a b → MomentsAt D cc δ (B.eNat χ) lam Ω → PtMom (ambOf s B χ cD) a b lam ι (fun τ => TaylorLogMetric.lamC lam (cD (s.iT τ)) / Ω) (star (ϖ : X.E) / (ϖ : X.E)) := by
  intro D X s cc δ B χ cD p _ lam ι Ω ϖ a b hX hs _ hp2 hcc hι hcD hϖ hN hco hsm ha hb hLa hE hM N N' hN1 hN2 t ⟨n, hn, ht⟩
  have hp : p.Prime := Fact.out
  obtain ⟨hδ, ⟨τ₀⟩, -, -, -, hLa⟩ := hLa
  have hL := (hLa N N' hN1 hN2).2
  have hadm := (GlobalTheory.T.fieldIso_lattices_form_taylor_correspond D X s cc δ B χ cD a b hs).2.1 N N' ha hb hN1 hN2
  have hn0 : n ≠ 0 := by rintro rfl; exact hp.ne_one (by simpa using hn)
  obtain ⟨N₀, hN₀, hM⟩ := hM a b _ _ hadm (pu s (emb (ambOf s B χ cD) t)) ⟨n, Nat.pos_of_ne_zero hn0, hn, by
    have := pu_mem B χ cD hs ht
    rwa [Nat.cast_smul_eq_nsmul, emb, map_nsmul] at this⟩
  obtain ⟨r, bb, hbb⟩ := GlobalTheory.T.admissible_lattice_basis_exists D cc δ p a b _ _ hp hcc hadm
  obtain ⟨μ, hμ, hM⟩ := hM r bb hbb
  choose β hβ hβm using fun i => exists_pt B χ cD hs hδ τ₀ (hbb.2 i)
  obtain ⟨hα, hα1⟩ := al_unit (ambOf s B χ cD) hX hδ hL lam ι hn0 ht
  set α := alV (ambOf s B χ cD).d (ambOf s B χ cD).sc (emb (ambOf s B χ cD) t) with hαd
  have hα0 : α ≠ 0 := Complex.exp_ne_zero _
  have hcj : ((X.conjO ϖ : 𝓞 X.E) : X.E) = star (ϖ : X.E) := rfl
  have hNE : (ϖ : X.E) * star (ϖ : X.E) = p := by
    have := congrArg (fun z : 𝓞 X.E => (z : X.E)) hN
    simpa [← hcj] using this
  have hpE : (p : X.E) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hϖ0 : (ϖ : X.E) ≠ 0 := left_ne_zero_of_mul (hNE ▸ hpE)
  have hϖ1 : star (ϖ : X.E) ≠ 0 := right_ne_zero_of_mul (hNE ▸ hpE)
  set v : X.E := (N₀ : X.E) * (star (ϖ : X.E) / (ϖ : X.E)) with hv
  have hpv : (p : X.E) * v = ((N₀ * X.conjO ϖ ^ 2 : 𝓞 X.E) : X.E) := by
    push_cast
    change _ = _ * star (ϖ : X.E) ^ 2
    rw [hv, ← hNE]; field_simp
  have hvv : star v * v = ((N₀ ^ 2 : 𝓞 X.E) : X.E) := by
    push_cast
    rw [hv, star_mul, star_div₀, star_star, star_natCast]; field_simp
  obtain ⟨κ, hκ⟩ := (SplitK.splitk D X s (X.conjO ϖ) p hs fun τ τ' => by rw [hcj, hX.emb_star, hX.emb_star, hϖ τ τ']).1
  obtain ⟨κ', hκ'⟩ := (SplitK.splitk D X s ϖ p hs hϖ).1
  have hgood : ∀ y ∈ per (ambOf s B χ cD) N N', pu s (emb (ambOf s B χ cD) (v • y)) ∈
      goodLifts D (TaylorLogMetric.tor0 D cc δ) lam N₀ 1 (s.lat N) (s.lat N') := fun y hy => by
    refine AddSubgroup.subset_closure ⟨κ ^ 2, ?_, _, pu_mem B χ cD hs hy, ?_⟩
    · have h1 : D.host.conj (((κ ^ 2 : 𝓞 D.host.K) : D.host.K) : D.host.E) = ((((κ' : D.host.K)) ^ 2 : D.host.K) : D.host.E) := by
        push_cast
        rw [map_pow, hκ, hκ', ← hs.2, hcj, star_star]
      rw [h1, ← GlobalTheory.InducedType.restrict_K D (s.iT τ₀)]
      push_cast
      rw [hκ', ← map_pow, ← hs.1, hι]
      exact norm_sq_le (ι.comp (X.emb τ₀)) ϖ _ hN hco (hsm τ₀)
    · rw [pu_emb_smul B χ cD hs (κ := (κ : D.host.K) ^ 2 * N₀ / p)]
      · push_cast
        simp
      · push_cast
        rw [hκ, hcj, ← map_natCast s.iE N₀, ← map_natCast s.iE p, ← map_pow, ← map_mul, ← map_div₀, hv, ← hNE]
        congr 1; field_simp
  have key : ∀ k : HomE X.E a b × (DVar X.Tau a b →₀ ℕ), ∃ g : C(Fin r → ℤ_[p], ℂ_[p]), k.1 ∈ per (ambOf s B χ cD) N N' →
      jetC (ambOf s B χ cD).cD (Wx (ambOf s B χ cD) (v • k.1) (Wx (ambOf s B χ cD) t ((ambOf s B χ cD).e a b N N'))) k.2
        ∈ TaylorLogMetric.Qbar ∧
      TaylorLogMetric.lamC lam (jetC (ambOf s B χ cD).cD
        (Wx (ambOf s B χ cD) (v • k.1) (Wx (ambOf s B χ cD) t ((ambOf s B χ cD).e a b N N'))) k.2) = TaylorLogMetric.lamC lam α * μ g ∧
      ∀ c : Fin r → ℕ, g (fun i => (c i : ℤ_[p])) =
        TaylorLogMetric.lamC lam (brkE (ambOf s B χ cD) (v • k.1) (∑ i, (c i : X.E) • β i)) *
          ptTab ι (fun τ => TaylorLogMetric.lamC lam (cD (s.iT τ)) / Ω) (∑ i, (c i : X.E) • β i) k.2 := by
    rintro ⟨y, m⟩
    by_cases hy : y ∈ per (ambOf s B χ cD) N N'
    swap
    · exact ⟨0, fun h => absurd h hy⟩
    obtain ⟨hC, hJ⟩ := hM 1 _ (hgood y hy)
    obtain ⟨q, hq⟩ : ∃ q : ℤ, coc (ambOf s B χ cD) (v • y) (v • y) = q := by
      rw [((CocInt.cocycle_integral X _ a b N N' hX hδ hL).1 _ _ _).1, smul_smul, hvv]
      exact coc_int _ hX hδ hL hy (Submodule.smul_mem _ _ hy)
    have h7 := (Heis.calculus X (ambOf s B χ cD) a b).2.2.2.2.2.2.1
    have hjet := jetC_pu B χ cD hs α hα0 _ _ (h7 _ _ (h7 _ _ (hE N N' hN1 hN2))) (Wx_Wx B χ cD hs hp2 N N' (v • y) t q hq) m
    obtain ⟨g₀, hg₀⟩ := exists_cont (p := p)
      (fun c : Fin r → ℕ => TaylorLogMetric.lamC lam (brkE (ambOf s B χ cD) (v • y) (∑ i, (c i : X.E) • β i))) fun c c' => by
        have h1 : ∑ i, ((c i + p * c' i : ℕ) : X.E) • β i = ∑ i, (c i : X.E) • β i + (p : X.E) • ∑ i, (c' i : X.E) • β i := by
          simp only [Nat.cast_add, Nat.cast_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
        rw [h1, brk_per _ hX hδ hL]
        · rw [smul_smul, hpv]; exact Submodule.smul_mem _ _ hy
        · exact Submodule.sum_mem _ fun i _ => by
            rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (hβ i) _
    obtain ⟨l, γ, yy, hγ1, hγ2⟩ := GlobalTheory.MonoJet.monomial_eq_sum_jet D p a b lam (m.mapDomain fun v => (s.iT v.1, v.2))
    let G : Fin l → C(Fin r → ℤ_[p], ℂ_[p]) := fun i =>
      g₀ * ⟨fun c => ∏ j, TaylorLogMetric.pairN D lam Ω bb (yy i j) c, continuous_finset_prod _ fun j _ => continuous_pairN lam Ω bb _⟩
    have hG := fun i => hJ _ (yy i) (G i) fun c => by
      change g₀ _ * _ = _
      rw [hg₀]
      congr 2
      rw [← funext hβm, ← mat_sum, ← pu_emb B χ cD hs, TaylorLogMetric.kap, Hf_pu B χ cD hs, brkE, brk, altE, neg_mul]
    obtain ⟨c1, c2⟩ := lamC_prod lam m (fun k => cD (s.iT k.1)) fun k => hcD _
    obtain ⟨f1, f2⟩ := lamC_fact lam m
    refine ⟨(m.prod fun k n => TaylorLogMetric.lamC lam (cD (s.iT k.1)) ^ n) • ∑ i, γ i • G i, fun _ => ⟨?_, ?_, fun c => ?_⟩⟩
    · rw [hjet]; exact mul_mem hα (mul_mem c1 (mul_mem f1 (hC _)))
    · rw [hjet, lamC_mul lam hα (mul_mem c1 (mul_mem f1 (hC _))), lamC_mul lam c1 (mul_mem f1 (hC _)), lamC_mul lam f1 (hC _),
        c2, f2]
      simp only [map_smul, map_sum, smul_eq_mul, ← hG, ← hγ1, Finsupp.prod_mapDomain_index_inj ren_inj]
      rfl
    · rw [ptTab_eq lam hs hι, hγ2, mat_sum]
      simp only [G, hβm, ContinuousMap.smul_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk, hg₀,
        pairN_nat, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  choose g hg using key
  refine ⟨N₀, hN₀, fun y hy m => (hg (y, m) hy).1, ?_⟩
  refine clo_congr (clo_mul (J := fun k => μ (g k)) ?_ (TaylorLogMetric.lamC lam α) hα1.le) subset_rfl subset_rfl fun k hk => (hg k hk).2.1
  refine clo_push (Riemann.riemann_sums p r μ _ g hμ) (fun c => ∑ i, (c i : X.E) • β i) (fun c => ?_)
    (fun c k hk => (hg k hk).2.2 c) fun _ _ => rfl
  exact Submodule.sum_mem _ fun i _ => by
    rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (hβ i) _
