-- Prove2me | solution 1 for GlobalTheory.T.holomorphicAdelicForm_of_boundedSection
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:22:36.489134+00:00
-- url     : https://prove2.me/submissions/928c2ef7-bba6-418e-9bf6-ac2a3a3d4b37

import Mathlib
import Definitions.hex_6d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSection
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSectionStatement
import Theorems.hex_3b.hex_6f.Thm_Formalism_L2_Pj_adel_muPin
import Theorems.hex_8c.hex_2f.Thm_Formalism_L2_Pj_pnorm_eq_of_unit
import Theorems.hex_c2.hex_9b.Thm_GlobalTheory_HolDict_BackHol_archM_mul
import Theorems.hex_d6.hex_29.Thm_GlobalTheory_HolDict_BackHol_archM_of_fin
import Theorems.hex_8d.hex_df.Thm_GlobalTheory_HolDict_BackHol_continuous_archM
import Theorems.hex_26.hex_88.Thm_GlobalTheory_HolDict_BackHol_holSec_of_isSec
import Theorems.hex_2c.hex_ce.Thm_GlobalTheory_HolDict_BackHol_topGroup
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_HolDict_frDoms_open_preconnected_stable
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_e7.hex_ab.Thm_GlobalTheory_T_discreteSeriesModel_unitary_irreducible_orthonormal
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_T_flagDomain_frames_eq_gramFrames_unitary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.BackHol
variable {D : D7}
theorem continuous_of_holAd {θ : InfFam D} (hθ : IsInfFam θ) {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S}
    (hM : HolShape M) {w : D.what₂.Tau → Fin V.rank → ℤ} {φ : GA D V → ℂ} (hφ : HolAd θ M w φ)
    (U : Subgroup (GA D V)) (hU : IsOpen (U : Set (GA D V))) (hl : ∀ k ∈ U, k ∈ GfC V → ∀ g, φ (g * k) = φ g) :
    Continuous φ := by
  classical
  haveI := topGroup V
  obtain ⟨L, hL1, -, hLc, hUG, hLa, -, hdec, hcomm, -⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  have horth : ∀ τ, OrthFr (gramAt D V τ) (nNeg (M.ε τ)) (x0Mat M τ) := fun τ =>
    ((GlobalTheory.T.discreteSeriesModel_unitary_irreducible_orthonormal D V S M τ).2.2.2 hM).1
  obtain ⟨-, -, hst, hx0⟩ := GlobalTheory.HolDict.frDoms_open_preconnected_stable V.rank D.what₂.Tau (gramAt D V) (fun τ => nNeg (M.ε τ)) (x0Mat M) horth
  rw [continuous_iff_continuousAt]
  intro h
  obtain ⟨f, ⟨P, ⟨hPd, -⟩, hfP⟩, hf⟩ := hφ h
  let A : GA D V → D.what₂.Tau → Mt V.rank := fun g τ => archM V (θ τ) (h⁻¹ * g)
  have hA : Continuous A := continuous_pi fun τ =>
    (continuous_archM V (hθ τ)).comp (continuous_const.mul continuous_id)
  have hAU : ∀ g, A g ∈ UG (gramAt D V) := fun g => hUG _
  have hu : Continuous fun g => L (A g) := hLc.comp_continuous hA hAU
  have ha : Continuous fun g => (L (A g))⁻¹ * (h⁻¹ * g) := hu.inv.mul (continuous_const.mul continuous_id)
  have hafin : ∀ g, (L (A g))⁻¹ * (h⁻¹ * g) ∈ GfC V := by
    intro g
    obtain ⟨a, ha, u, hu, e⟩ := hdec (h⁻¹ * g)
    have e1 : A g = fun τ => archM V (θ τ) u := by
      funext τ
      show archM V (θ τ) (h⁻¹ * g) = _
      rw [e, archM_mul, archM_of_fin V _ ha, one_mul]
    rw [e1, hLa u hu, e, hcomm a ha u hu, inv_mul_cancel_left]
    exact ha
  have hah : (L (A h))⁻¹ * (h⁻¹ * h) ∈ U := by
    have e1 : A h = fun τ => archM V (θ τ) 1 := by
      funext τ
      show archM V (θ τ) (h⁻¹ * h) = _
      rw [inv_mul_cancel]
    rw [e1, hLa 1 (one_mem _)]
    simpa using U.one_mem
  have hN : {g | (L (A g))⁻¹ * (h⁻¹ * g) ∈ U} ∈ 𝓝 h := (hU.preimage ha).mem_nhds hah
  have hx : Continuous fun g => (fun τ => (A g τ * x0Mat M τ : Mt V.rank) : D.what₂.Tau → Fin V.rank → Fin V.rank → ℂ) :=
    continuous_pi fun τ => ((continuous_apply τ).comp hA).matrix_mul continuous_const
  have hmem : ∀ g, (fun τ => (A g τ * x0Mat M τ : Mt V.rank) : D.what₂.Tau → Fin V.rank → Fin V.rank → ℂ) ∈
      frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)) := by
    intro g
    have := hst _ (hAU g) (fun _ => 1) (fun _ => ⟨by simp, fun a c hac => Matrix.one_apply_ne hac.ne'⟩) _ hx0
    simp only [Matrix.mul_one] at this
    exact this
  have hc := hPd.continuousOn.comp_continuous hx hmem
  refine hc.continuousAt.congr ?_
  filter_upwards [hN] with g hg
  have e : g = h * L (A g) * ((L (A g))⁻¹ * (h⁻¹ * g)) := by group
  have e2 : (fun τ => archM V (θ τ) (L (A g))) = A g := funext (hL1 _ (hAU g)).2
  conv_rhs => rw [e, hl _ hg (hafin g), hf _ (hL1 _ (hAU g)).1, e2, hfP _ (hAU g)]
  rfl
end GlobalTheory.HolDict.BackHol
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.BackHol
variable {D : D7}
theorem holForm_adel : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, (∀ k, (X k).IsBddSec (la k) (P k)) → HolForm θ M w (Kf : Set (GA D V)) (fun _ => 1) (adel V dict (muPin V dict mu c) P) := by
  classical
  intro D θ V S M w r hr Comp X la dict mu c Kf hM G P hP
  have hfd := GlobalTheory.T.flagDomain_frames_eq_gramFrames_unitary D θ V S M w r hr Comp X la dict mu c Kf hM G
  subst hr
  obtain ⟨th, -, hl, hk, -, hdom, -⟩ := G.unif
  obtain ⟨hmul, hnorm, hrat, hunit⟩ := G.muUnit
  have hsec : ∀ k, (X k).IsSec (la k) (P k) := fun k => (hP k).1
  have hinv : ∀ k, ∀ γ ∈ (X k).Γ, ∀ x ∈ (X k).dom, P k (ReciprocityTheory.ChartRestriction.G.FD.lact γ x) = P k x := by
    intro k γ hγ x hx
    rw [(hsec k).2.2 γ hγ x hx, G.chi k γ hγ, one_mul]
  have hlev : ∀ k ∈ Kf, ∀ g, adel V dict (muPin V dict mu c) P (g * k) = adel V dict (muPin V dict mu c) P g := by
    intro k hk' g
    obtain ⟨γ', hγ', he⟩ := hk k hk' g
    rw [adel_muPin, adel_muPin, he, hmul, G.muK k hk', mul_one]
    exact congrArg _ (hinv _ γ' hγ' _ (hdom g))
  have hhol : HolAd θ M w (adel V dict (muPin V dict mu c) P) := by
    obtain ⟨L, -, -, -, hUG, -⟩ := GlobalTheory.RealLift.exists_real_lift D θ V G.inf
    have horth : ∀ τ, OrthFr (gramAt D V τ) (nNeg (M.ε τ)) (x0Mat M τ) := fun τ =>
      ((GlobalTheory.T.discreteSeriesModel_unitary_irreducible_orthonormal D V S M τ).2.2.2 hM).1
    obtain ⟨-, -, hst, hx0⟩ := GlobalTheory.HolDict.frDoms_open_preconnected_stable V.rank D.what₂.Tau (gramAt D V) (fun τ => nNeg (M.ε τ)) (x0Mat M) horth
    have hst' : ∀ u ∈ UG (gramAt D V), ∀ x ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)),
        (fun τ => (u τ * Matrix.of (x τ) : Mt V.rank)) ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)) := by
      intro u hu x hx
      have := hst u hu (fun _ => 1) (fun _ => ⟨by simp, fun a c hac => Matrix.one_apply_ne hac.ne'⟩) _ hx
      simp only [Matrix.mul_one] at this
      exact this
    obtain ⟨m, hmu, hw⟩ := G.wt
    intro h
    obtain ⟨γ, -, -, hγ⟩ := G.base.2.2 h
    obtain ⟨e, he, hed, -⟩ := hfd (dict h).1
    have hA : ∀ x ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)),
        trFr e (fun ρ => archM V (θ ρ) (γ * h)) x ∈ (X (dict h).1).dom := by
      intro x hx
      rw [hed]
      have h1 := hst' _ (hUG (γ * h)) x hx
      have h2 : (fun ρ a b => trFr e (fun ρ => archM V (θ ρ) (γ * h)) x (e ρ) (Fin.cast rfl a) (Fin.cast rfl b)) =
          fun τ => (archM V (θ τ) (γ * h) * Matrix.of (x τ) : Mt V.rank) := by
        funext ρ a b
        simp only [trFr, Equiv.symm_apply_apply, Fin.cast_eq_self]
      rw [h2]
      exact h1
    have hs := holSec_of_isSec (X (dict h).1) (la _) (P _) (hsec _) e (gramAt D V) (fun τ => nNeg (M.ε τ))
      (fun ρ => archM V (θ ρ) (γ * h)) hA m w (fun ρ a => hw _ ρ (e ρ) (he ρ) a)
      (c (dict h).1 * mu h * (∏ ρ, (x0Mat M ρ).det ^ m ρ)⁻¹)
    refine ⟨_, ⟨_, hs, fun _ _ => rfl⟩, fun u hu => ?_⟩
    obtain ⟨γ', hγ', x, hx, hxe⟩ := hγ u hu
    have hxe' : x = trFr e (fun ρ => archM V (θ ρ) (γ * h))
        (fun ρ => (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)) := by
      funext τ
      have h1 := hxe (e.symm τ) τ (by rw [← he, Equiv.apply_symm_apply])
      rw [archM_mul, Matrix.mul_assoc] at h1
      funext a b
      exact congrFun (congrFun h1 a) b
    have hxd : x ∈ (X (dict h).1).dom := by
      rw [hxe']
      exact hA _ (hst' _ (hUG u) _ hx0)
    have hne : (∏ ρ, (x0Mat M ρ).det ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun ρ _ => zpow_ne_zero _ (hx0 ρ).1
    have e3 : (∏ ρ, (Matrix.of (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)).det ^ m ρ) =
        mu u * ∏ ρ, (x0Mat M ρ).det ^ m ρ := by
      rw [hmu u hu, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [← mul_zpow, ← Matrix.det_mul]
      rfl
    rw [adel_muPin, hx, hmul]
    show c (dict h).1 * (mu h * mu u) * P (dict h).1 (ReciprocityTheory.ChartRestriction.G.FD.lact γ' x) =
      c (dict h).1 * mu h * (∏ ρ, (x0Mat M ρ).det ^ m ρ)⁻¹ *
        (∏ ρ, (Matrix.of (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)).det ^ m ρ) *
        P (dict h).1 (trFr e (fun ρ => archM V (θ ρ) (γ * h))
          (fun ρ => (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)))
    rw [hinv _ γ' hγ' x hxd, ← hxe', e3]
    field_simp
  obtain ⟨U, hU, hUK⟩ := G.levOpen
  have hlU : ∀ k ∈ U, k ∈ GfC V → ∀ g,
      adel V dict (muPin V dict mu c) P (g * k) = adel V dict (muPin V dict mu c) P g :=
    fun k h1 h2 => hlev k (hUK k h1 h2)
  refine ⟨⟨fun γ hγ g => ?_, ⟨U, hU, hlU⟩, continuous_of_holAd G.inf hM hhol U hU hlU⟩, ?_,
    fun k hk' g => by rw [hlev k hk' g, one_mul], hhol⟩
  · obtain ⟨γ', hγ', he⟩ := hl γ hγ g
    rw [adel_muPin, adel_muPin, he, hmul, hrat γ hγ, one_mul]
    exact congrArg _ (hinv _ γ' hγ' _ (hdom g))
  · haveI := G.fin
    choose B hB using fun k => (hP k).2
    obtain ⟨B₀, hB₀⟩ := (Set.finite_range B).bddAbove
    obtain ⟨C, hC⟩ := G.cBdd
    refine ⟨C * B₀, fun g => ?_⟩
    rw [adel_muPin, norm_mul, norm_mul, hnorm, mul_one,
      ← pnorm_eq_of_unit (X (dict g).1) (la (dict g).1) (P (dict g).1) (dict g).2 (hunit g)]
    have h0 : 0 ≤ (X (dict g).1).pnorm (la (dict g).1) (P (dict g).1) (dict g).2 := by
      rw [pnorm_eq_of_unit _ _ _ _ (hunit g)]
      exact norm_nonneg _
    exact mul_le_mul (hC _) ((hB _ _ (hdom g)).trans (hB₀ ⟨_, rfl⟩)) h0 ((norm_nonneg _).trans (hC (dict g).1))
end GlobalTheory.HolDict.BackHol
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, (∀ k, (X k).IsBddSec (la k) (P k)) → HolForm θ M w (Kf : Set (GA D V)) (fun _ => 1) (adel V dict (muPin V dict mu c) P) := by
  first | exact @GlobalTheory.HolDict.BackHol.holForm_adel | exact GlobalTheory.HolDict.BackHol.holForm_adel | (intros; apply GlobalTheory.HolDict.BackHol.holForm_adel <;> assumption)
