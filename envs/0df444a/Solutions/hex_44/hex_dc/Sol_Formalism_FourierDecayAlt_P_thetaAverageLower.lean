-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.thetaAverageLower
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:39:25.02518+00:00
-- url     : https://prove2.me/submissions/aee23ae9-cc3b-4006-b936-d379f05495b4

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_03.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanNormSquaredBound
import Theorems.hex_41.hex_37.Thm_Formalism_FourierDecayAlt_P_MeanNormSquaredBound_abstract_bound
import Theorems.hex_dc.hex_7b.Thm_Formalism_FourierDecayAlt_P_MeanNormSquaredBound_norm_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open MeanNormSquaredBound
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.A6.ThxLower := by
  intro GI A2V UGE ExponentialIntegralMeasures CSA MM CPSD KG GRC AB CNE CM PL K _ _ _ R ψ hD hchar m hm n₀ F Om Lc hF hOm D
  classical
  set Sg : Finset K := (D.A ×ˢ D.B).image (fun p => p.1 + p.2) with hSg
  have hLat : IsLat (perp ψ D.L₂) := (PL K R ψ hD hchar D.L₂ D.lat₂).1
  have hAL : ∀ ρ ∈ D.A, ρ ∈ D.L₂ := D.repsA.1
  have hBR : ∀ b ∈ D.B, b ∈ R.toAddSubgroup := D.repsB.1
  have hmemSg : ∀ ρ ∈ D.A, ∀ b ∈ D.B, ρ + b ∈ Sg := by
    intro ρ hρ b hb
    exact Finset.mem_image.mpr ⟨(ρ, b), Finset.mem_product.mpr ⟨hρ, hb⟩, rfl⟩
  have hSgL : ∀ σ ∈ Sg, σ ∈ D.L₂ := by
    intro σ hσ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    exact D.L₂.add_mem (hAL _ hp1) (D.le₂ (hBR _ hp2))
  obtain ⟨V, hV, hGI⟩ := GI K R ψ hD hchar m hm n₀ F hF Om Sg (perp ψ D.L₂) hOm hLat D.omStable
    D.nsInv (by
      intro σ hσ σ' hσ' l hl
      exact hl _ (D.L₂.sub_mem (hSgL σ hσ) (hSgL σ' hσ')))
  refine ⟨V, hV, ?_⟩
  intro t τ cr ht hcr hsh z₁ hz₁ a

  set F' : Finset (Point K × Kˣ) := F ×ˢ Sg.image τ with hF'
  have hmemF' : ∀ h ∈ F, ∀ ρ ∈ D.A, ∀ b ∈ D.B, (h, τ (ρ + b)) ∈ F' := by
    intro h hh ρ hρ b hb
    exact Finset.mem_product.mpr ⟨hh, Finset.mem_image_of_mem τ (hmemSg ρ hρ b hb)⟩
  obtain ⟨hc1, hc2⟩ := CPSD KG ExponentialIntegralMeasures MM K R ψ hD m cr (cutSet m Om t) F' hcr (by
    intro p hp p' hp'
    rw [hF _ (Finset.mem_product.mp hp).1, hF _ (Finset.mem_product.mp hp').1])
  obtain ⟨n, u₀, T, hT, hG, hGc⟩ := GRC (Point K × Kˣ) F'
    (fun p p' => uGram R ψ m cr Set.univ p.1 p'.1 p.2 p'.2)
    (fun p p' => uGram R ψ m cr (cutSet m Om t) p.1 p'.1 p.2 p'.2) hc1 hc2

  obtain ⟨r₁, r₂, hr, hr₁, hr₂⟩ := abstract_bound AB F a D.A D.B
    (fun h p => u₀ (h, τ (p.1 + p.2))) T hT (fun ρ => ψ (-(z₁ * ρ))) (fun b => ψ (-(z₁ * b)))
    (fun ρ _ => norm_psi ψ hD.unitary _) (by
      intro h hh h' hh' ρ hρ ρ' hρ' b hb b' hb' hne
      simp only
      rw [hG _ (hmemF' h' hh' ρ' hρ' b' hb') _ (hmemF' h hh ρ hρ b hb)]
      simp only
      rw [UGE ExponentialIntegralMeasures CSA MM K R ψ hD m h' h _ _ cr (by rw [hF h hh, hF h' hh']) hcr]
      by_contra hcon
      have hNs : Ns R ψ m h' h (τ (ρ' + b')) (τ (ρ + b)) ≠ 0 := fun h0 => hcon (by rw [h0, mul_zero])
      have hmem := A2V K R ψ hD m hm h' h _ _ (by rw [hF h hh, hF h' hh']) hNs
      rw [hsh ρ' hρ' b' hb', hsh ρ hρ b hb] at hmem
      have h5 : ρ' - ρ ∈ R.toAddSubgroup := by
        have h6 : ρ' - ρ = (((t⁻¹ : Kˣ) : K) + (ρ' + b') - (((t⁻¹ : Kˣ) : K) + (ρ + b))) + (b - b') := by
          ring
        rw [h6]
        exact R.toAddSubgroup.add_mem hmem (R.toAddSubgroup.sub_mem (hBR b hb) (hBR b' hb'))
      obtain ⟨x, _, hx⟩ := D.repsA.2 ρ' (hAL ρ' hρ')
      have e1 := hx ρ ⟨hρ, h5⟩
      have e2 := hx ρ' ⟨hρ', by rw [sub_self]; exact R.toAddSubgroup.zero_mem⟩
      exact hne (e1.trans e2.symm))
  have hr₁' : (r₁ : ℂ) = ∑ h ∈ F, ∑ h' ∈ F, a h * conj (a h') *
      ((D.A.card : ℂ)⁻¹ * NsK R ψ (m + 1) h h' z₁) := by
    rw [hr₁]
    refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun h' hh' => ?_
    congr 1
    rw [← CNE CM PL K R ψ hD hchar (m + 1) F Om Lc D hOm.2.1 z₁ hz₁ h hh h' hh']
    congr 1
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' => ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1', hp2'⟩ := Finset.mem_product.mp hp'
    rw [hGc _ (hmemF' h hh p.1 hp1 p.2 hp2) _ (hmemF' h' hh' p'.1 hp1' p'.2 hp2')]
    simp only
    rw [hGI t _ _ cr ht hcr _ (hmemSg p.1 hp1 p.2 hp2) _ (hmemSg p'.1 hp1' p'.2 hp2')
      (hsh p.1 hp1 p.2 hp2) (hsh p'.1 hp1' p'.2 hp2') h hh h' hh']
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    have q1 : -(z₁ * p.1) + -(z₁ * p.2) = -(z₁ * (p.1 + p.2)) := by ring
    have q2 : -(z₁ * p'.1) + -(z₁ * p'.2) = -(z₁ * (p'.1 + p'.2)) := by ring
    rw [q1, q2]
  have hr₂' : (r₂ : ℂ) = ∑ h ∈ F, ∑ h' ∈ F, a h * conj (a h') *
      ((D.A.card : ℂ)⁻¹ * thx R ψ m cr D.A D.B τ z₁ h h') := by
    rw [hr₂]
    refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun h' hh' => ?_
    congr 2
    unfold thx
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    congr 1
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun b' hb' => ?_
    simp only
    rw [hG _ (hmemF' h hh ρ hρ b hb) _ (hmemF' h' hh' ρ hρ b' hb')]
  have hApos : 0 < (D.A.card : ℝ) := by
    obtain ⟨x, hx, _⟩ := D.repsA.2 0 D.L₂.zero_mem
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx.1⟩
  have hAne : (D.A.card : ℂ) ≠ 0 := by
    exact_mod_cast hApos.ne'
  have hfin : ∑ h ∈ F, ∑ h' ∈ F, a h * conj (a h') *
      (thx R ψ m cr D.A D.B τ z₁ h h' - NsK R ψ (m + 1) h h' z₁) =
      (((D.A.card : ℝ) * (r₂ - r₁) : ℝ) : ℂ) := by
    push_cast
    rw [hr₁', hr₂', ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    field_simp
  rw [hfin]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact mul_nonneg hApos.le (sub_nonneg.mpr hr)
end Formalism.FourierDecayAlt.P
