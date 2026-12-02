-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln17_PCutBoundGal_InFP__aeval_3b97a36853c5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:49:08.302221+00:00
-- url     : https://prove2.me/submissions/4c495917-6c48-4b93-9ff3-86af81c9ae57

import Definitions.hex_b9.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InIOfMemPi0Lattice
import Definitions.hex_7a.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsRhoZeroOfPi0
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.FrobeniusPowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17 Formalism.MainNotions.N.Ln17.PCutBoundGal
open Formalism.MainNotions.N.Ln17.PCutBoundRep Formalism.MainNotions.N.Ln17.PCutBoundRho
variable (W : LocWach PD LL O v n) {T : LocLat G Qp LL O}
variable {c' : ZMod n} {e : ℕ} {Λ : LetA O n}
theorem _root_.solution (hT : IsCrys PD T.ρ) (hP2 : Formalism.MainNotions.DeltaInvariantLattices.P2W W)
    (hΛ : ∃ R ∈ W.AΔ, ∃ R' ∈ W.AΔ, R * R' = 1 ∧ W.γA W.gam Λ = R * Λ) {x : W.DD T}
    (h : InFP W T c' e 1 (Λ • x)) (P : Polynomial O) :
    InFP W T c' e 1 (Λ • Polynomial.aeval (W.γ T) P x)  := by
  have hsm : ∀ (g : W.Gam) (a : LetA O n) (y : W.DD T), W.γD T g (a • y) = letγ (n := n) (W.γ₀ g) a • W.γD T g y := by
    intro g a y
    rw [← algebraMap_smul W.EE a y, W.γD_smul, W.γE_ext, algebraMap_smul]
  have hl : ∀ (g : W.Gam) (i : ZMod n), letγ (n := n) (W.γ₀ g) (letE (O := O) i) = letE i := by
    intro g i
    funext j
    simp [letγ, letE, Pi.single_apply]
  have hΔ : ∀ (g : W.Gam) (x : W.DD T), x ∈ W.NΔ T → W.γD T g x ∈ W.NΔ T := by
    intro g x hx
    refine ⟨W.N_Γ T g x hx.1, fun δ hδ => ?_⟩
    rw [← W.γD_mul, mul_comm, W.γD_mul, hx.2 δ hδ]
  have hNl : ∀ (g : W.Gam) (i : ZMod n) (x : W.DD T), x ∈ W.Nl T i → W.γD T g x ∈ W.Nl T i := by
    intro g i x hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨W.γD T g y, W.N_Γ T g y hy, ?_⟩
    show (letE (O := O) i : LetA O n) • (W.γD T g y) = W.γD T g ((letE (O := O) i : LetA O n) • y)
    rw [hsm, hl]
  have hA : ∀ (g : W.Gam) (a : LetA O n), a ∈ W.AΔ → W.γA g a ∈ W.AΔ := by
    intro g a ha δ hδ
    have hc : W.γ₀ δ * W.γ₀ g = W.γ₀ g * W.γ₀ δ := by rw [← map_mul, ← map_mul, mul_comm]
    have hcomm : W.γA δ (W.γA g a) = W.γA g (W.γA δ a) := by
      funext i
      have := congrArg (fun f : PowerSeries O →ₐ[O] PowerSeries O => f (a i)) hc
      simpa [LocWach.γA, letγ] using this
    rw [hcomm, ha δ hδ]
  have hφγ : ∀ (g : W.Gam) (e : ℕ) (x : W.DD T), W.γD T g (((W.φD T) ^ e) x) = ((W.φD T) ^ e) (W.γD T g x) := by
    intro g e
    induction e with
    | zero => intro x; simp
    | succ e ih =>
      intro x
      have h4 : ∀ y : W.DD T, ((W.φD T) ^ (e + 1)) y = (W.φD T) (((W.φD T) ^ e) y) := by
        intro y; rw [pow_succ']; rfl
      rw [h4, h4, ← ih, ← W.φγ_comm]
  have hPp : ∀ (g : W.Gam) (c : ZMod n) (e : ℕ) (y : W.DD T), y ∈ Pp W T c e → W.γD T g y ∈ Pp W T c e := by
    intro g c e y hy
    refine AddSubgroup.closure_induction (p := fun y _ => W.γD T g y ∈ Pp W T c e) ?_ ?_ ?_ ?_ hy
    · rintro z ⟨a, ha, x, hx, rfl⟩
      rw [hsm, hφγ]
      exact AddSubgroup.subset_closure ⟨W.γA g a, hA g a ha, W.γD T g x, ⟨hΔ g x hx.1, hNl g c x hx.2⟩, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro x _ hx
      rw [map_neg]
      exact neg_mem hx
  have hsmPp : ∀ (r : LetA O n), r ∈ W.AΔ → ∀ y : W.DD T, y ∈ Pp W T c' e → r • y ∈ Pp W T c' e := by
    intro r hr y hy
    refine AddSubgroup.closure_induction (p := fun y _ => r • y ∈ Pp W T c' e) ?_ ?_ ?_ ?_ hy
    · rintro z ⟨a, ha, x, hx, rfl⟩
      rw [smul_smul]
      exact AddSubgroup.subset_closure ⟨r * a, W.AΔ.mul_mem hr ha, x, hx, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [smul_add]
      exact add_mem hx hy
    · intro x _ hx
      rw [smul_neg]
      exact neg_mem hx
  obtain ⟨R, hR, R', hR', hRR, hgam⟩ := hΛ
  have step : ∀ z : W.DD T, Λ • z ∈ Pp W T c' e → Λ • W.γD T W.gam z ∈ Pp W T c' e := by
    intro z hz
    have h1 : W.γD T W.gam (Λ • z) = letγ (n := n) (W.γ₀ W.gam) Λ • W.γD T W.gam z := hsm W.gam Λ z
    have h2 : (R * Λ) • W.γD T W.gam z = W.γD T W.gam (Λ • z) := by
      rw [h1, ← hgam]; rfl
    have h3 : Λ • W.γD T W.gam z = R' • W.γD T W.gam (Λ • z) := by
      rw [← h2, smul_smul, ← mul_assoc, mul_comm R' R, hRR, one_mul]
    rw [h3]
    exact hsmPp R' hR' _ (hPp W.gam c' e _ hz)
  have hx0 : Λ • x ∈ Pp W T c' e := by
    obtain ⟨y, hy, hxy⟩ := h
    rw [hxy, one_smul]; exact hy
  have iter : ∀ k : ℕ, Λ • ((W.γ T) ^ k) x ∈ Pp W T c' e := by
    intro k
    induction k with
    | zero => simpa using hx0
    | succ k ih =>
      have : ((W.γ T) ^ (k + 1)) x = W.γD T W.gam (((W.γ T) ^ k) x) := by rw [pow_succ']; rfl
      rw [this]
      exact step _ ih
  have hmem : Λ • Polynomial.aeval (W.γ T) P x ∈ Pp W T c' e := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, LinearMap.add_apply, smul_add]
      exact add_mem hp hq
    | monomial k c =>
      have e1 : Polynomial.aeval (W.γ T) (Polynomial.monomial k c) x = c • ((W.γ T) ^ k) x := by
        simp [Polynomial.aeval_monomial]
      rw [e1, smul_algebra_smul_comm c Λ, ← algebraMap_smul (LetA O n) c]
      exact hsmPp _ (W.AΔ.algebraMap_mem c) _ (iter k)
  exact ⟨_, hmem, (one_smul _ _).symm⟩



