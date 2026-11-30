-- Prove2me | solution 1 for CustomHedge.Exist.Supplement.theorem_ec1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:49.158544+00:00
-- url     : https://prove2.me/submissions/e07d289b-93e3-441c-8094-db67b5b27166

import Mathlib
import Definitions.hex_2d.hex_32.Def_CustomHedge_Exist_Model
import Definitions.hex_52.hex_21.Def_CustomHedge_Exist_Supplement_Galerkin

open CustomHedge
open CustomHedge.Exist
open CustomHedge.Exist.Supplement

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω EX EY EI : Type*} [MeasurableSpace Ω] [MeasurableSpace EX]
  [MeasurableSpace EY] [MeasurableSpace EI]

/-- Theorem EC.1 (p. ec12). Let `r_XI < 1` and let `w₁, w₂, …` be a basis of `ℍ_X = L²_{X,0}`.
(i) For every `n ≥ 1`, every orthonormal basis `e₁, …, eₙ` of `Span⟨w₁, …, wₙ⟩` and the
change-of-basis matrix `Tₙ` (`w_j = ∑_k (Tₙ)_{kj} e_k`), the system
`Tₙ⁻¹ (𝕀ₙ - Mₙ) Tₙ hⁿ = γⁿ` has exactly one solution `hⁿ ∈ ℝⁿ`.
(ii) The design equation `H₀ = Π^X_0 + T[H₀]` has a unique solution `H*₀ ∈ ℍ_X`, and for any
such choices of `e`, `Tₙ` (`n ≥ 1`) with solutions `hⁿ`, `∑_{j ≤ n} hⁿ_j w_j → H*₀` in `L²`. -/
theorem solution (M : Market Ω EX EY EI) (hS : M.Standing) (hr : M.maxCorr < 1)
    (w : ℕ → Ω → ℝ) (hw : IsCenteredBasis M w) :
    (∀ n : ℕ, 1 ≤ n → ∀ (e : Fin n → Ω → ℝ) (Tn : Matrix (Fin n) (Fin n) ℝ),
        IsGalerkinFrame M w n e Tn → ∃! h : Fin n → ℝ, GalerkinSystem M e Tn h) ∧
      ∃ H₀ : Ω → ℝ, InCentered M.P M.FX H₀ ∧ H₀ =ᵐ[M.P] M.Pi0X + M.T H₀ ∧
        (∀ H₀' : Ω → ℝ, InCentered M.P M.FX H₀' → H₀' =ᵐ[M.P] M.Pi0X + M.T H₀' →
          H₀' =ᵐ[M.P] H₀) ∧
        ∀ (e : ∀ n : ℕ, Fin n → Ω → ℝ) (Tm : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ)
          (h : ∀ n : ℕ, Fin n → ℝ),
          (∀ n : ℕ, 1 ≤ n →
            IsGalerkinFrame M w n (e n) (Tm n) ∧ GalerkinSystem M (e n) (Tm n) (h n)) →
          Tendsto (fun n => l2norm M.P (fun ω => galerkinApprox w (h n) ω - H₀ ω)) atTop
            (𝓝 0) := by
              rename_i mΩ mX mY mI
              obtain ⟨hP, hX, hY, hI, hrev, hpos, hDm, hD0, hD1, hD2, hrho, ha⟩ := hS
              have := hP
              have hFX : M.FX ≤ mΩ := hX.comap_le
              have hFI : M.FI ≤ mΩ := hI.comap_le
              obtain ⟨hwc, hwi, hwd⟩ := hw
              -- inner products
              have hin : ∀ (f g : Ω → ℝ) (u v : Lp ℝ 2 M.P), u =ᵐ[M.P] f → v =ᵐ[M.P] g →
                  ∫ ω, f ω * g ω ∂M.P = inner ℝ u v := by
                intro f g u v hu hv
                rw [L2.inner_def]
                apply integral_congr_ae
                filter_upwards [hu, hv] with ω h1 h2
                rw [h1, h2]
                simp [inner, mul_comm]
              have hnorm : ∀ (f : Ω → ℝ) (u : Lp ℝ 2 M.P), u =ᵐ[M.P] f → l2norm M.P f = ‖u‖ := by
                intro f u hu
                unfold l2norm
                have := hin f f u u hu hu
                simp only [pow_two]
                rw [this, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
              -- projections
              have proj : ∀ Z : {m : MeasurableSpace Ω // m ≤ mΩ}, ∃ Q : Lp ℝ 2 M.P →L[ℝ] Lp ℝ 2 M.P,
                  (∀ f g, inner ℝ (Q f) g = inner ℝ f (Q g)) ∧ (∀ f, ‖Q f‖ ≤ ‖f‖) ∧
                  (∀ u : Lp ℝ 2 M.P, Q u =ᵐ[M.P] M.P[u | Z.1]) := by
                intro Z
                refine ⟨(lpMeas ℝ ℝ Z.1 2 M.P).subtypeL ∘L condExpL2 ℝ ℝ Z.2, ?_, ?_, ?_⟩
                · intro f g
                  exact inner_condExpL2_left_eq_right Z.2
                · intro f
                  exact norm_condExpL2_coe_le Z.2 f
                · intro u
                  have h1 := (Lp.memLp u).condExpL2_ae_eq_condExp (𝕜 := ℝ) Z.2
                  rw [Lp.toLp_coeFn] at h1
                  exact h1
              obtain ⟨PX, PXs, PXn, PXc⟩ := proj ⟨M.FX, hFX⟩
              obtain ⟨PI, PIs, PIn, PIc⟩ := proj ⟨M.FI, hFI⟩
              simp only at PXc PIc
              have PXc' : ∀ (u : Lp ℝ 2 M.P) (f : Ω → ℝ), u =ᵐ[M.P] f → PX u =ᵐ[M.P] M.P[f | M.FX] :=
                fun u f h => (PXc u).trans (condExp_congr_ae h)
              have PIc' : ∀ (u : Lp ℝ 2 M.P) (f : Ω → ℝ), u =ᵐ[M.P] f → PI u =ᵐ[M.P] M.P[f | M.FI] :=
                fun u f h => (PIc u).trans (condExp_congr_ae h)
              -- idempotent
              have PXi : ∀ u, PX (PX u) = PX u := by
                intro u
                apply Lp.ext
                refine (PXc' _ _ (PXc u)).trans ?_
                rw [condExp_of_stronglyMeasurable hFX stronglyMeasurable_condExp integrable_condExp]
                exact (PXc u).symm
              have PIi : ∀ u, PI (PI u) = PI u := by
                intro u
                apply Lp.ext
                refine (PIc' _ _ (PIc u)).trans ?_
                rw [condExp_of_stronglyMeasurable hFI stronglyMeasurable_condExp integrable_condExp]
                exact (PIc u).symm
              -- the constant one
              obtain ⟨one, hone⟩ : ∃ one : Lp ℝ 2 M.P, one =ᵐ[M.P] fun _ => (1 : ℝ) :=
                ⟨(memLp_const (1 : ℝ)).toLp _, MemLp.coeFn_toLp _⟩
              have PX1 : PX one = one := by
                apply Lp.ext
                refine (PXc' _ _ hone).trans ?_
                rw [condExp_const hFX]
                exact hone.symm
              have PI1 : PI one = one := by
                apply Lp.ext
                refine (PIc' _ _ hone).trans ?_
                rw [condExp_const hFI]
                exact hone.symm
              have hmean : ∀ (f : Ω → ℝ) (u : Lp ℝ 2 M.P), u =ᵐ[M.P] f → ∫ ω, f ω ∂M.P = inner ℝ one u := by
                intro f u hu
                rw [← hin _ _ _ _ hone hu]
                simp
              -- the space V
              obtain ⟨V, hVdef⟩ : ∃ V : Set (Lp ℝ 2 M.P), ∀ u, u ∈ V ↔ (PX u = u ∧ inner ℝ one u = 0) :=
                ⟨{u | PX u = u ∧ inner ℝ one u = 0}, fun u => Iff.rfl⟩
              have V0 : (0 : Lp ℝ 2 M.P) ∈ V := by rw [hVdef]; simp
              have Vadd : ∀ u v, u ∈ V → v ∈ V → u + v ∈ V := by
                intro u v hu hv
                rw [hVdef] at *
                refine ⟨by rw [map_add, hu.1, hv.1], by rw [inner_add_right, hu.2, hv.2, add_zero]⟩
              have Vsmul : ∀ (c : ℝ) u, u ∈ V → c • u ∈ V := by
                intro c u hu
                rw [hVdef] at *
                refine ⟨by rw [map_smul, hu.1], by rw [inner_smul_right, hu.2, mul_zero]⟩
              have Vsub : ∀ u v, u ∈ V → v ∈ V → u - v ∈ V := by
                intro u v hu hv
                have := Vadd u _ hu (Vsmul (-1) v hv)
                rwa [neg_one_smul, ← sub_eq_add_neg] at this
              have Vsum : ∀ (n : ℕ) (F : Fin n → Lp ℝ 2 M.P), (∀ k, F k ∈ V) → ∑ k, F k ∈ V := by
                intro n F hF
                exact Finset.sum_induction F (· ∈ V) (fun a b ha hb => Vadd a b ha hb) V0 (fun k _ => hF k)
              have Vclosed : IsClosed V := by
                have : V = {u | PX u = u} ∩ {u | inner ℝ one u = 0} := by
                  ext u; exact hVdef u
                rw [this]
                exact (isClosed_eq PX.continuous continuous_id).inter
                  (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
              have Vof : ∀ (f : Ω → ℝ) (u : Lp ℝ 2 M.P), InCentered M.P M.FX f → u =ᵐ[M.P] f → u ∈ V := by
                intro f u hf hu
                rw [hVdef]
                refine ⟨?_, ?_⟩
                · apply Lp.ext
                  refine (PXc' _ _ hu).trans ?_
                  rw [condExp_of_stronglyMeasurable hFX hf.1.1 (hf.1.2.integrable one_le_two)]
                  exact hu.symm
                · rw [← hmean _ _ hu]; exact hf.2
              -- centered representatives
              have repX : ∀ u : Lp ℝ 2 M.P, u ∈ V → InCentered M.P M.FX (M.P[u | M.FX]) ∧
                  u =ᵐ[M.P] M.P[u | M.FX] := by
                intro u hu
                rw [hVdef] at hu
                have h1 : u =ᵐ[M.P] M.P[u | M.FX] := by
                  have := PXc u
                  rwa [hu.1] at this
                refine ⟨⟨⟨stronglyMeasurable_condExp, (memLp_congr_ae h1).1 (Lp.memLp u)⟩, ?_⟩, h1⟩
                rw [hmean _ _ h1, hu.2]
              -- the correlation bound
              have hvar : ∀ (m : {m : MeasurableSpace Ω // m ≤ mΩ}) (f : Ω → ℝ) (u : Lp ℝ 2 M.P),
                  InCentered M.P m.1 f → u =ᵐ[M.P] f → variance f M.P = ‖u‖ ^ 2 := by
                intro m f u hf hu
                rw [variance_eq_integral hf.1.2.1.aemeasurable, hf.2, ← real_inner_self_eq_norm_sq,
                  ← hin _ _ _ _ hu hu]
                simp [pow_two]
              have hpear : ∀ (φ ψ : Ω → ℝ) (u v : Lp ℝ 2 M.P), InCentered M.P M.FX φ →
                  InCentered M.P M.FI ψ → u =ᵐ[M.P] φ → v =ᵐ[M.P] ψ →
                  pearsonCorr M.P φ ψ = inner ℝ u v / (‖u‖ * ‖v‖) := by
                intro φ ψ u v hφ hψ hu hv
                unfold pearsonCorr
                rw [hvar ⟨_, hFX⟩ φ u hφ hu, hvar ⟨_, hFI⟩ ψ v hψ hv, hφ.2, hψ.2, ← hin _ _ _ _ hu hv,
                  ← mul_pow, Real.sqrt_sq (by positivity)]
                simp
              obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = max M.maxCorr 0 := ⟨_, rfl⟩
              have hr0 : 0 ≤ r := by rw [hrdef]; exact le_max_right _ _
              have hr1 : r < 1 := by rw [hrdef]; exact max_lt hr one_pos
              have hcorr : ∀ u, u ∈ V → ‖PI u‖ ≤ r * ‖u‖ := by
                intro u hu
                by_cases h0 : ‖PI u‖ = 0
                · rw [h0]; positivity
                have hp : 0 < ‖PI u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
                have hp' : 0 < ‖u‖ := lt_of_lt_of_le hp (PIn u)
                obtain ⟨c1, c2⟩ := repX u hu
                have c3 : InCentered M.P M.FI (M.P[u | M.FI]) := by
                  refine ⟨⟨stronglyMeasurable_condExp, (memLp_congr_ae (PIc u)).1 (Lp.memLp _)⟩, ?_⟩
                  rw [hmean _ _ (PIc u), ← PIs, PI1]
                  exact ((hVdef u).1 hu).2
                have hle : pearsonCorr M.P (M.P[u | M.FX]) (M.P[u | M.FI]) ≤ M.maxCorr := by
                  apply le_csSup
                  · refine ⟨1, ?_⟩
                    rintro x ⟨φ, ψ, hφ, hψ, hv1, hv2, rfl⟩
                    rw [hpear φ ψ (hφ.1.2.toLp φ) (hψ.1.2.toLp ψ) hφ hψ (MemLp.coeFn_toLp _)
                      (MemLp.coeFn_toLp _)]
                    exact div_le_one_of_le₀ (real_inner_le_norm _ _) (by positivity)
                  · refine ⟨_, _, c1, c3, ?_, ?_, rfl⟩
                    · rw [hvar ⟨_, hFX⟩ _ u c1 c2]; positivity
                    · rw [hvar ⟨_, hFI⟩ _ _ c3 (PIc u)]; positivity
                rw [hpear _ _ u (PI u) c1 c3 c2 (PIc u)] at hle
                have hii : inner ℝ u (PI u) = ‖PI u‖ ^ 2 := by
                  rw [← real_inner_self_eq_norm_sq, PIs, PIi]
                rw [hii] at hle
                have h5 : ‖PI u‖ ^ 2 / (‖u‖ * ‖PI u‖) = ‖PI u‖ / ‖u‖ := by
                  field_simp
                rw [h5] at hle
                have h6 : ‖PI u‖ / ‖u‖ ≤ r := hle.trans (by rw [hrdef]; exact le_max_left _ _)
                exact (div_le_iff₀ hp').1 h6
              -- the operator
              have AV : ∀ u, u ∈ V → PX (PI u) ∈ V := by
                intro u hu
                rw [hVdef]
                refine ⟨PXi _, ?_⟩
                rw [← PXs, PX1, ← PIs, PI1]
                exact ((hVdef u).1 hu).2
              have An : ∀ u, u ∈ V → ‖PX (PI u)‖ ≤ r * ‖u‖ := fun u hu => (PXn _).trans (hcorr u hu)
              have As : ∀ u v, u ∈ V → v ∈ V → inner ℝ (PX (PI u)) v = inner ℝ u (PX (PI v)) := by
                intro u v hu hv
                rw [PXs, ((hVdef v).1 hv).1, PIs, ← PXs u, ((hVdef u).1 hu).1]
              have Acoe : ∀ u, u ∈ V → (1 - r) * ‖u‖ ^ 2 ≤ inner ℝ (u - PX (PI u)) u := by
                intro u hu
                rw [inner_sub_left, real_inner_self_eq_norm_sq]
                have h1 := real_inner_le_norm (PX (PI u)) u
                have h2 := mul_le_mul_of_nonneg_right (An u hu) (norm_nonneg u)
                nlinarith
              have TA : ∀ (f : Ω → ℝ) (u : Lp ℝ 2 M.P), u =ᵐ[M.P] f → PX (PI u) =ᵐ[M.P] M.T f :=
                fun f u hu => PXc' _ _ (PIc' _ _ hu)
              -- right-hand side
              have hK : MemLp M.K 2 M.P := hpos.add (hD2.const_mul _)
              obtain ⟨k, hk⟩ : ∃ k : Lp ℝ 2 M.P, k =ᵐ[M.P] M.K := ⟨hK.toLp _, MemLp.coeFn_toLp _⟩
              obtain ⟨b, hb⟩ : ∃ b, b = -PX (k - PI k) := ⟨_, rfl⟩
              have hbc : b =ᵐ[M.P] M.Pi0X := by
                have h1 : (k - PI k : Lp ℝ 2 M.P) =ᵐ[M.P] M.K - M.P[M.K | M.FI] :=
                  (Lp.coeFn_sub _ _).trans (hk.sub (PIc' _ _ hk))
                rw [hb]
                exact (Lp.coeFn_neg _).trans (PXc' _ _ h1).neg
              have hbV : b ∈ V := by
                rw [hVdef, hb]
                refine ⟨by rw [map_neg, PXi], ?_⟩
                rw [inner_neg_right, ← PXs, PX1, inner_sub_right, ← PIs, PI1, sub_self, neg_zero]
              -- fixed point
              obtain ⟨u, huV, hufix⟩ : ∃ u, u ∈ V ∧ u = b + PX (PI u) := by
                have hmaps : Set.MapsTo (fun u => b + PX (PI u)) V V := fun u hu => Vadd _ _ hbV (AV u hu)
                have hc : ContractingWith ⟨r, hr0⟩ (hmaps.restrict _ V V) := by
                  refine ⟨hr1, LipschitzWith.of_dist_le_mul ?_⟩
                  rintro ⟨x, hx⟩ ⟨y, hy⟩
                  have h1 := An (x - y) (Vsub x y hx hy)
                  rw [map_sub, map_sub] at h1
                  simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm, add_sub_add_left_eq_sub]
                  exact h1
                obtain ⟨y, hy, hfix, _⟩ := hc.exists_fixedPoint' Vclosed.isComplete hmaps V0 (edist_ne_top _ _)
                exact ⟨y, hy, hfix.symm⟩
              obtain ⟨W, hW⟩ : ∃ W : ℕ → Lp ℝ 2 M.P, ∀ j, W j =ᵐ[M.P] w j :=
                ⟨fun j => (hwc j).1.2.toLp _, fun j => MemLp.coeFn_toLp _⟩
              have hWV : ∀ j, W j ∈ V := fun j => Vof _ _ (hwc j) (hW j)
              have hsum : ∀ (n : ℕ) (c : Fin n → ℝ) (F : Fin n → Lp ℝ 2 M.P) (f : Fin n → Ω → ℝ),
                  (∀ j, F j =ᵐ[M.P] f j) → (∑ j, c j • F j : Lp ℝ 2 M.P) =ᵐ[M.P] fun ω => ∑ j, c j * f j ω := by
                intro n c F f hF
                have h1 := Lp.coeFn_finsetSum Finset.univ (fun j => c j • F j)
                have h2 : ∀ᵐ ω ∂M.P, ∀ j, F j ω = f j ω := ae_all_iff.2 hF
                have h3 : ∀ᵐ ω ∂M.P, ∀ j, (c j • F j : Lp ℝ 2 M.P) ω = c j * F j ω := by
                  refine ae_all_iff.2 fun j => ?_
                  filter_upwards [Lp.coeFn_smul (c j) (F j)] with ω hω
                  rw [hω]; simp
                filter_upwards [h1, h2, h3] with ω e1 e2 e3
                rw [e1]
                simp only [Finset.sum_apply]
                exact Finset.sum_congr rfl fun j _ => by rw [e3, e2]
              -- frames
              have frame : ∀ (n : ℕ) (e : Fin n → Ω → ℝ) (Tn : Matrix (Fin n) (Fin n) ℝ),
                  IsGalerkinFrame M w n e Tn → IsUnit Tn.det ∧ ∃ E : Fin n → Lp ℝ 2 M.P,
                    (∀ k, E k =ᵐ[M.P] e k) ∧ (∀ k, E k ∈ V) ∧
                    (∀ j : Fin n, W j = ∑ k, Tn k j • E k) ∧
                    (∀ j k, inner ℝ (E j) (E k) = if j = k then (1 : ℝ) else 0) := by
                intro n e Tn ⟨ho, hwe⟩
                have hall : ∀ᵐ ω ∂M.P, ∀ j : Fin n, w j ω = ∑ k, Tn k j * e k ω := ae_all_iff.2 hwe
                have hdet : IsUnit Tn.det := by
                  rw [isUnit_iff_ne_zero]
                  intro h0
                  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
                  apply hc0
                  apply hwi n c
                  filter_upwards [hall] with ω hω
                  simp only [hω, Pi.zero_apply, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  apply Finset.sum_eq_zero
                  intro l _
                  have := congrFun hc l
                  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
                  calc ∑ x, c x * (Tn l x * e l ω) = (∑ x, Tn l x * c x) * e l ω := by
                        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
                    _ = 0 := by rw [this, zero_mul]
                refine ⟨hdet, fun k => ∑ j : Fin n, Tn⁻¹ j k • W j, ?_⟩
                have hEe : ∀ k, (∑ j : Fin n, Tn⁻¹ j k • W j : Lp ℝ 2 M.P) =ᵐ[M.P] e k := by
                  intro k
                  refine (hsum n (fun j => Tn⁻¹ j k) (fun j => W j) (fun j => w j) (fun j => hW j)).trans ?_
                  filter_upwards [hall] with ω hω
                  simp only [hω, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  have hinv := Matrix.mul_nonsing_inv Tn hdet
                  calc ∑ l, ∑ x, Tn⁻¹ x k * (Tn l x * e l ω) = ∑ l, (Tn * Tn⁻¹) l k * e l ω := by
                        refine Finset.sum_congr rfl fun l _ => ?_
                        rw [Matrix.mul_apply, Finset.sum_mul]
                        exact Finset.sum_congr rfl fun x _ => by ring
                    _ = e k ω := by
                        rw [hinv]
                        simp [Matrix.one_apply]
                refine ⟨hEe, ?_, ?_, ?_⟩
                · exact fun k => Vsum _ _ fun j => Vsmul _ _ (hWV j)
                · intro j
                  apply Lp.ext
                  refine (hW j).trans ((hwe j).trans ?_)
                  exact (hsum n (fun l => Tn l j) _ e hEe).symm
                · intro j l
                  rw [← hin _ _ _ _ (hEe j) (hEe l)]
                  exact ho j l
              -- matrix action
              have hmul : ∀ (n : ℕ) (e : Fin n → Ω → ℝ) (E : Fin n → Lp ℝ 2 M.P),
                  (∀ k, E k =ᵐ[M.P] e k) → (∀ k, E k ∈ V) →
                  (∀ j k, inner ℝ (E j) (E k) = if j = k then (1 : ℝ) else 0) →
                  ∀ (y : Fin n → ℝ) (l : Fin n), ((1 - galerkinM M e).mulVec y) l
                    = inner ℝ ((∑ j, y j • E j) - PX (PI (∑ j, y j • E j))) (E l) := by
                intro n e E hE hEV hEo y l
                have hUV : (∑ j, y j • E j) ∈ V := Vsum _ _ fun j => Vsmul _ _ (hEV j)
                rw [inner_sub_left, As _ _ hUV (hEV l), sum_inner, sum_inner, Matrix.sub_mulVec,
                  Matrix.one_mulVec, Pi.sub_apply]
                congr 1
                · simp [inner_smul_left, hEo]
                · simp only [Matrix.mulVec, dotProduct]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have : galerkinM M e l j = inner ℝ (PX (PI (E l))) (E j) := by
                    unfold galerkinM
                    exact hin _ _ _ _ (TA _ _ (hE l)) (hE j)
                  rw [this, real_inner_smul_left, mul_comm, real_inner_comm]
              have hdetM : ∀ (n : ℕ) (e : Fin n → Ω → ℝ) (E : Fin n → Lp ℝ 2 M.P),
                  (∀ k, E k =ᵐ[M.P] e k) → (∀ k, E k ∈ V) →
                  (∀ j k, inner ℝ (E j) (E k) = if j = k then (1 : ℝ) else 0) →
                  IsUnit (1 - galerkinM M e).det := by
                intro n e E hE hEV hEo
                rw [isUnit_iff_ne_zero]
                intro h0
                obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
                apply hy0
                have hUV : (∑ j, y j • E j) ∈ V := Vsum _ _ fun j => Vsmul _ _ (hEV j)
                have h1 : inner ℝ ((∑ j, y j • E j) - PX (PI (∑ j, y j • E j))) (∑ j, y j • E j) = (0 : ℝ) := by
                  conv_lhs => rw [inner_sum]
                  apply Finset.sum_eq_zero
                  intro l _
                  rw [real_inner_smul_right, ← hmul n e E hE hEV hEo y l, hy]
                  simp
                have h2 := Acoe _ hUV
                rw [h1] at h2
                have h3 : ‖∑ j, y j • E j‖ ^ 2 ≤ 0 := by
                  by_contra hcon
                  push Not at hcon
                  nlinarith
                have h4 : ∑ j, y j • E j = 0 := by
                  have : ‖∑ j, y j • E j‖ = 0 := by nlinarith [norm_nonneg (∑ j, y j • E j)]
                  exact norm_eq_zero.1 this
                ext l
                have h5 : inner ℝ (∑ j, y j • E j) (E l) = y l := by
                  rw [sum_inner]
                  simp [inner_smul_left, hEo]
                rw [h4, inner_zero_left] at h5
                simp [← h5]
              refine ⟨?_, M.P[u | M.FX], (repX u huV).1, ?_, ?_, ?_⟩
              · intro n hn e Tn hfr
                obtain ⟨hdet, E, hE, hEV, hWE, hEo⟩ := frame n e Tn hfr
                have hd := hdetM n e E hE hEV hEo
                have hSd : IsUnit (Tn⁻¹ * (1 - galerkinM M e) * Tn).det := by
                  rw [Matrix.det_mul, Matrix.det_mul]
                  exact ((Matrix.isUnit_nonsing_inv_det Tn hdet).mul hd).mul hdet
                refine ⟨(Tn⁻¹ * (1 - galerkinM M e) * Tn)⁻¹.mulVec (galerkinGamma M e Tn), ?_, ?_⟩
                · change (Tn⁻¹ * (1 - galerkinM M e) * Tn).mulVec
                    ((Tn⁻¹ * (1 - galerkinM M e) * Tn)⁻¹.mulVec (galerkinGamma M e Tn)) = galerkinGamma M e Tn
                  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSd, Matrix.one_mulVec]
                · intro h hh
                  unfold GalerkinSystem at hh
                  rw [← hh, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSd, Matrix.one_mulVec]
              · have h1 := (repX u huV).2
                have h2 := TA _ _ h1
                refine h1.symm.trans ?_
                have h3 : (u : Ω → ℝ) =ᵐ[M.P] (b + PX (PI u) : Lp ℝ 2 M.P) := by rw [← hufix]
                exact h3.trans ((Lp.coeFn_add _ _).trans (hbc.add h2))
              · intro H hH hHe
                obtain ⟨v, hv⟩ : ∃ v : Lp ℝ 2 M.P, v =ᵐ[M.P] H := ⟨hH.1.2.toLp _, MemLp.coeFn_toLp _⟩
                have hvV : v ∈ V := Vof _ _ hH hv
                have hvfix : v = b + PX (PI v) := by
                  apply Lp.ext
                  refine hv.trans (hHe.trans ?_)
                  exact ((Lp.coeFn_add _ _).trans (hbc.add (TA _ _ hv))).symm
                have hd : v - u = PX (PI (v - u)) := by
                  rw [map_sub, map_sub]
                  conv_lhs => rw [hvfix, hufix]
                  abel
                have h1 := An _ (Vsub _ _ hvV huV)
                rw [← hd] at h1
                have h2 : ‖v - u‖ = 0 := by nlinarith [norm_nonneg (v - u)]
                have h3 : v = u := sub_eq_zero.1 (norm_eq_zero.1 h2)
                rw [h3] at hv
                exact hv.symm.trans (repX u huV).2
              · intro e Tm h hall
                -- approximations
                have hUc : ∀ n, (∑ j : Fin n, h n j • W j : Lp ℝ 2 M.P) =ᵐ[M.P] galerkinApprox w (h n) :=
                  fun n => hsum n (h n) (fun j => W j) (fun j => w j) (fun j => hW j)
                have hUV : ∀ n, (∑ j : Fin n, h n j • W j : Lp ℝ 2 M.P) ∈ V :=
                  fun n => Vsum _ _ fun j => Vsmul _ _ (hWV j)
                have hl : ∀ n, l2norm M.P (fun ω => galerkinApprox w (h n) ω - (M.P[u | M.FX]) ω)
                    = ‖(∑ j : Fin n, h n j • W j) - u‖ := by
                  intro n
                  apply hnorm
                  exact (Lp.coeFn_sub _ _).trans ((hUc n).sub (repX u huV).2)
                -- Galerkin orthogonality
                have hgal : ∀ n, 1 ≤ n → ∀ j : Fin n,
                    inner ℝ ((∑ j : Fin n, h n j • W j) - PX (PI (∑ j : Fin n, h n j • W j)) - b) (W j)
                      = (0 : ℝ) := by
                  intro n hn
                  obtain ⟨hfr, hsys⟩ := hall n hn
                  obtain ⟨hdet, E, hE, hEV, hWE, hEo⟩ := frame n (e n) (Tm n) hfr
                  have hU : (∑ j : Fin n, h n j • W j) = ∑ k, ((Tm n).mulVec (h n)) k • E k := by
                    simp only [hWE, Finset.smul_sum, Matrix.mulVec, dotProduct, Finset.sum_smul]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
                    rw [smul_smul, mul_comm]
                  have hs2 : (1 - galerkinM M (e n)).mulVec ((Tm n).mulVec (h n)) = galerkinCoord M (e n) := by
                    unfold GalerkinSystem galerkinGamma at hsys
                    have := congrArg (Tm n).mulVec hsys
                    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
                      Matrix.one_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
                      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul] at this
                    rw [Matrix.mulVec_mulVec, this]
                  have hEz : ∀ l, inner ℝ ((∑ j : Fin n, h n j • W j) -
                      PX (PI (∑ j : Fin n, h n j • W j)) - b) (E l) = (0 : ℝ) := by
                    intro l
                    have h1 := hmul n (e n) E hE hEV hEo ((Tm n).mulVec (h n)) l
                    rw [hs2, ← hU] at h1
                    have h2 : galerkinCoord M (e n) l = inner ℝ b (E l) := by
                      unfold galerkinCoord
                      exact hin _ _ _ _ hbc (hE l)
                    rw [inner_sub_left, ← h1, h2, sub_self]
                  intro j
                  rw [hWE j, inner_sum]
                  apply Finset.sum_eq_zero
                  intro l _
                  rw [real_inner_smul_right, hEz l, mul_zero]
                -- Céa
                have hcea : ∀ n, 1 ≤ n → ∀ N, N ≤ n → ∀ c : Fin N → ℝ,
                    (1 - r) * ‖(∑ j : Fin n, h n j • W j) - u‖ ≤ 2 * ‖u - ∑ j : Fin N, c j • W j‖ := by
                  intro n hn N hN c
                  obtain ⟨U, hUdef⟩ : ∃ U, U = (∑ j : Fin n, h n j • W j) := ⟨_, rfl⟩
                  obtain ⟨v, hvdef⟩ : ∃ v, v = ∑ j : Fin N, c j • W j := ⟨_, rfl⟩
                  have hg := hgal n hn
                  have hUVn := hUV n
                  rw [← hUdef] at hg hUVn ⊢
                  rw [← hvdef]
                  have hR : U - PX (PI U) - b = (U - u) - PX (PI (U - u)) := by
                    have hbu : b = u - PX (PI u) := eq_sub_of_add_eq hufix.symm
                    rw [map_sub, map_sub, hbu]
                    abel
                  rw [hR] at hg
                  have hgU : inner ℝ ((U - u) - PX (PI (U - u))) U = (0 : ℝ) := by
                    nth_rewrite 3 [hUdef]
                    rw [inner_sum]
                    refine Finset.sum_eq_zero fun j _ => ?_
                    rw [real_inner_smul_right, hg j, mul_zero]
                  have hgv : inner ℝ ((U - u) - PX (PI (U - u))) v = (0 : ℝ) := by
                    rw [hvdef, inner_sum]
                    refine Finset.sum_eq_zero fun j _ => ?_
                    have hgj : inner ℝ ((U - u) - PX (PI (U - u))) (W j) = (0 : ℝ) := hg (Fin.castLE hN j)
                    rw [real_inner_smul_right, hgj, mul_zero]
                  have hD := Vsub _ _ hUVn huV
                  have h1 := Acoe _ hD
                  have h2 : inner ℝ ((U - u) - PX (PI (U - u))) (U - u)
                      = -(inner ℝ ((U - u) - PX (PI (U - u))) (u - v) : ℝ) := by
                    rw [inner_sub_right, inner_sub_right, hgU, hgv]; ring
                  have h3 : -(inner ℝ ((U - u) - PX (PI (U - u))) (u - v) : ℝ)
                      ≤ ‖(U - u) - PX (PI (U - u))‖ * ‖u - v‖ :=
                    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
                  have h4 : ‖(U - u) - PX (PI (U - u))‖ ≤ 2 * ‖U - u‖ := by
                    have := norm_sub_le (U - u) (PX (PI (U - u)))
                    have h5 := An _ hD
                    nlinarith [norm_nonneg (U - u)]
                  have h6 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (u - v))
                  rcases (norm_nonneg (U - u)).eq_or_lt with h0 | h0
                  · rw [← h0, mul_zero]; positivity
                  · have h7 : ((1 - r) * ‖U - u‖) * ‖U - u‖ ≤ (2 * ‖u - v‖) * ‖U - u‖ := by
                      nlinarith
                    exact le_of_mul_le_mul_right h7 h0
                rw [Metric.tendsto_atTop]
                intro ε hε
                obtain ⟨N, c, hc⟩ := hwd _ (repX u huV).1 ((1 - r) * ε / 2) (by
                  have : 0 < 1 - r := by linarith
                  positivity)
                have hc2 : l2norm M.P (fun ω => (M.P[u | M.FX]) ω - ∑ j : Fin N, c j * w j ω)
                    = ‖u - ∑ j : Fin N, c j • W j‖ := by
                  apply hnorm
                  exact (Lp.coeFn_sub _ _).trans ((repX u huV).2.sub
                    (hsum N c (fun j => W j) (fun j => w j) (fun j => hW j)))
                rw [hc2] at hc
                refine ⟨max N 1, fun n hn => ?_⟩
                have hk := hcea n (le_trans (le_max_right _ _) hn) N (le_trans (le_max_left _ _) hn) c
                rw [hl n, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
                have : 0 < 1 - r := by linarith
                by_contra hcon
                push Not at hcon
                have := mul_le_mul_of_nonneg_left hcon this.le
                linarith
