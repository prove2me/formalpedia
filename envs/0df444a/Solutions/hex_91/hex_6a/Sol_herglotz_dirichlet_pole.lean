-- Prove2me | solution 1 for herglotz_dirichlet_pole
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:16:14.931276+00:00
-- url     : https://prove2.me/submissions/23220172-3f09-4989-985b-185588f23d69

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_18.hex_0d.Thm_dirichlet_eigenfunctions_boundary
public import Theorems.hex_8e.hex_73.Thm_boundary_pole_asymptotic
public import Theorems.hex_db.hex_3c.Thm_herglotz_posDef
public import Theorems.hex_a5.hex_d4.Thm_herglotz_qform_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 rs) j = ENNReal.ofReal (k ^ 2))
    (C : ℝ) :
    ∀ᶠ r in 𝓝[<] rs,
      (∀ j : ℕ, 1 ≤ j → dirichletEigenvalue (F '' ball 0 r) j ≠ ENNReal.ofReal (k ^ 2)) →
      ∃ a : Fin J.card → CircFun, ∀ c : Fin J.card → ℂ, c ≠ 0 →
        C * ∫ θ in (0 : ℝ)..(2 * π),
            ‖herglotzWave k (∑ i, c i • a i) (F (r * exp (θ * I)))‖ ^ 2 <
          -(∫ θ in (0 : ℝ)..(2 * π),
            conj (herglotzWave k (∑ i, c i • a i) (F (r * exp (θ * I)))) *
              (fderiv ℝ (herglotzWave k (∑ i, c i • a i)) (F (r * exp (θ * I)))
                  (-I * dAng F r θ) -
                I * fderiv ℝ (herglotzWave k (∑ i, c i • a i)) (F (r * exp (θ * I)))
                  (dAng F r θ))).re := by
  obtain ⟨V, φ, hV, hsub, hφ1, hφH, hzero, hind⟩ :=
    dirichlet_eigenfunctions_boundary F U hU hDU hF hinj hk hrs J hJ
  have hev := boundary_pole_asymptotic F U hU hDU hF hrs V φ hV hsub hφ1 hzero hind C
  have hnear : ∀ᶠ r in 𝓝[<] rs, r ∈ Ioo 0 rs := Ioo_mem_nhdsLT hrs.1
  filter_upwards [hev, hnear] with r hr hrI _
  obtain ⟨a, ha⟩ := herglotz_posDef F U hU hDU hF hinj hk hrs φ hφH hrI C hr
  refine ⟨a, fun c hc => ?_⟩
  have h1 := ha c hc
  rw [herglotz_qform_eq F U hU hDU hF k ⟨hrI.1.le, hrI.2.le.trans hrs.2⟩ C a c] at h1
  linarith
