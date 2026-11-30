-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRadRedS.radRedSurj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:37:58.82308+00:00
-- url     : https://prove2.me/submissions/370096fb-a381-4879-bba4-64339891102a

import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Theorems.hex_05.hex_e5.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_contDiff_clm_comp
import Theorems.hex_2f.hex_0e.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_uw_mul
import Theorems.hex_66.hex_59.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_qr_of_dp
import Theorems.hex_4f.hex_30.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_phi_val
import Theorems.hex_89.hex_ba.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_muZ_uwb
import Theorems.hex_32.hex_60.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_qr_open
import Theorems.hex_20.hex_68.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_zeta_muZ
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_82.hex_f3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.NFRadRedS
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Classical
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}
private theorem mul_mul_mem_glev_last_of_mem_uwset {g h h' : Q.Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    (hh : h ∈ UWset k r z) (hh' : h' ∈ UWset k r z') : h * g * h' ∈ Glev k r (Fin.last r) := by
  obtain ⟨hu, hb, -⟩ := hh
  obtain ⟨hu', hb', -⟩ := hh'
  obtain ⟨hug, hbg⟩ := hg
  refine ⟨?_, fun a ha => ⟨?_, ?_⟩⟩
  · show (h * g * h')ᴴ * Hpk k r * (h * g * h') = Hpk k r
    have e1 : hᴴ * Hpk k r * h = Hpk k r := hu
    have e2 : gᴴ * Hpk k r * g = Hpk k r := hug
    have e3 : h'ᴴ * Hpk k r * h' = Hpk k r := hu'
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc h'ᴴ * (gᴴ * hᴴ) * Hpk k r * (h * g * h')
        = h'ᴴ * (gᴴ * (hᴴ * Hpk k r * h) * g) * h' := by simp only [Matrix.mul_assoc]
      _ = Hpk k r := by rw [e1, e2, e3]
  · rw [← Matrix.mulVec_mulVec, (hb' a).1, ← Matrix.mulVec_mulVec, (hbg a ha).1, (hb a).1]
  · rw [← Matrix.mulVec_mulVec, (hb' a).2, ← Matrix.mulVec_mulVec, (hbg a ha).2, (hb a).2]
private theorem one_mem_uwset_of_vec {z : Fin (2 * r + k + 1) → ℂ} : (1 : Q.Mx k r) ∈ UWset k r z :=
  ⟨by show (1 : Q.Mx k r)ᴴ * Hpk k r * 1 = Hpk k r; simp, fun _ => ⟨by simp, by simp⟩, by simp⟩
end Formalism.FourierDecayAlt.P.NFRadRedS
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedS
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Classical
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.NFRadRedS
theorem _root_.solution (hL : LocSec) (hR : RepSmooth) : NF.RadRedSurj := by
  intro Wp Wq _ _ _ _ _ _ k r z z' μsec π π' hB φ hφ
  obtain ⟨hk, hz, hz', hT, hT', hsec, hπ, hπ', hπc, hπc'⟩ := hB
  obtain ⟨hφs, hφf, hφ0⟩ := hφ
  have hzc : Continuous (zetaL k r z z' (Fin.last r)) := (Qx5.zetaL_contDiff k r z z' (Fin.last r)).continuous
  refine ⟨Phi k r z z' μsec π π' φ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    show Phi k r z z' μsec π π' φ x.1 x.2 = 0
    unfold Phi
    rw [dif_neg]
    exact fun h => hx h.1
  · rintro ⟨c₀, g₀⟩ ⟨hc₀, hg₀l, hg₀g⟩
    obtain ⟨V, hV, hg₀V, a, b, ha_s, hb_s, hab⟩ := hL k r z z' μsec hk hz hz' hT hT' hsec g₀ hg₀l hg₀g
    obtain ⟨ha₀, hb₀, -⟩ := hab g₀ hg₀V hg₀l hg₀g
    obtain ⟨VP, hVP, haVP, P, hPs, hPeq⟩ := hR Wp k r z π hz hT hπ hπc (a g₀) ha₀
    obtain ⟨VQ, hVQ, hbVQ, P', hP's, hP'eq⟩ := hR Wq k r z' π' hz' hT' hπ' hπc' (b g₀) hb₀
    have hSa : IsOpen (V ∩ a ⁻¹' VP) := ha_s.continuousOn.isOpen_inter_preimage hV hVP
    have hSb : IsOpen (V ∩ b ⁻¹' VQ) := hb_s.continuousOn.isOpen_inter_preimage hV hVQ
    have hpc : Continuous (fun x : (Fin r → ℂ) × Q.Mx k r => (x.1, zetaL k r z z' (Fin.last r) x.2)) :=
      continuous_fst.prodMk (hzc.comp continuous_snd)
    let U : Set ((Fin r → ℂ) × Q.Mx k r) :=
      Prod.snd ⁻¹' ((V ∩ a ⁻¹' VP) ∩ (V ∩ b ⁻¹' VQ)) ∩
        (fun x : (Fin r → ℂ) × Q.Mx k r => (x.1, zetaL k r z z' (Fin.last r) x.2)) ⁻¹' QR k r z z'
    have hU : IsOpen U :=
      (continuous_snd.isOpen_preimage _ (hSa.inter hSb)).inter (hpc.isOpen_preimage _ NFRadRedA.qr_open)
    have h1 : ContDiffOn ℝ ∞ (fun x : (Fin r → ℂ) × Q.Mx k r => P (a x.2)) U := by
      have ha' : ContDiffOn ℝ ∞ (fun x : (Fin r → ℂ) × Q.Mx k r => a x.2) U :=
        ha_s.comp contDiff_snd.contDiffOn (fun x hx => hx.1.1.1)
      exact hPs.comp ha' (fun x hx => hx.1.1.2)
    have h2 : ContDiffOn ℝ ∞ (fun x : (Fin r → ℂ) × Q.Mx k r => P' (b x.2)) U := by
      have hb' : ContDiffOn ℝ ∞ (fun x : (Fin r → ℂ) × Q.Mx k r => b x.2) U :=
        hb_s.comp contDiff_snd.contDiffOn (fun x hx => hx.1.2.1)
      exact hP's.comp hb' (fun x hx => hx.1.2.2)
    have h3 : ContDiffOn ℝ ∞ (fun x : (Fin r → ℂ) × Q.Mx k r => φ (x.1, zetaL k r z z' (Fin.last r) x.2)) U := by
      have hp : ContDiff ℝ ∞ (fun x : (Fin r → ℂ) × Q.Mx k r => (x.1, zetaL k r z z' (Fin.last r) x.2)) :=
        contDiff_fst.prodMk ((Qx5.zetaL_contDiff k r z z' (Fin.last r)).comp contDiff_snd)
      exact hφs.comp hp.contDiffOn (fun x hx => hx.2)
    have h4 : ContDiffOn ℝ ∞
        (fun x : (Fin r → ℂ) × Q.Mx k r => (φ (x.1, zetaL k r z z' (Fin.last r) x.2)).comp (P' (b x.2))) U :=
      contDiff_clm_comp.comp_contDiffOn (h3.prodMk h2)
    have h5 : ContDiffOn ℝ ∞ (fun x : (Fin r → ℂ) × Q.Mx k r =>
        (P (a x.2)).comp ((φ (x.1, zetaL k r z z' (Fin.last r) x.2)).comp (P' (b x.2)))) U :=
      contDiff_clm_comp.comp_contDiffOn (h1.prodMk h4)
    refine ⟨U, _, hU, ⟨⟨⟨hg₀V, haVP⟩, ⟨hg₀V, hbVQ⟩⟩, qr_of_dp hc₀ hg₀g⟩, h5, ?_⟩
    rintro ⟨c, g⟩ ⟨⟨⟨hgV, haP⟩, ⟨-, hbQ⟩⟩, hq⟩ hgl
    have hq' : (c, zetaL k r z z' (Fin.last r) g) ∈ QR k r z z' := hq
    have hgg : 0 < GGl k r z z' g := by
      unfold GGl
      exact sub_pos.mpr hq'.2
    obtain ⟨ha, hb, hfac⟩ := hab g hgV hgl hgg
    show Phi k r z z' μsec π π' φ c g = _
    rw [phi_val hπ hπ' hφf ⟨hq'.1, hgl, hgg⟩ ha hb hfac]
    show _ = (P (a g)).comp ((φ (c, zetaL k r z z' (Fin.last r) g)).comp (P' (b g)))
    rw [hPeq _ haP ha, hP'eq _ hbQ hb]
  · rintro ⟨c, g⟩ ⟨hc, hgl, hgg⟩ h hh h' hh'
    obtain ⟨V, -, hgV, a, b, -, -, hab⟩ := hL k r z z' μsec hk hz hz' hT hT' hsec g hgl hgg
    obtain ⟨ha, hb, hfac⟩ := hab g hgV hgl hgg
    have hzi : zetaL k r z z' (Fin.last r) (h * g * h') = zetaL k r z z' (Fin.last r) g :=
      Qx5.zeta_inv hh hh' g
    have hgg' : 0 < GGl k r z z' (h * g * h') := by
      have e : GGl k r z z' (h * g * h') = GGl k r z z' g := by unfold GGl; rw [hzi]
      rw [e]; exact hgg
    have hdom' : (c, h * g * h') ∈ DomR k r z z' := ⟨hc, mul_mul_mem_glev_last_of_mem_uwset hgl hh hh', hgg'⟩
    have hfac' : h * g * h' = (h * a g) * muZ k r μsec (zetaL k r z z' (Fin.last r) (h * g * h')) * (b g * h') := by
      rw [hzi]
      conv_lhs => rw [hfac]
      simp only [Matrix.mul_assoc]
    show Phi k r z z' μsec π π' φ c (h * g * h') = (π h).comp ((Phi k r z z' μsec π π' φ c g).comp (π' h'))
    rw [phi_val hπ hπ' hφf hdom' (uw_mul hh ha) (uw_mul hb hh') hfac',
      phi_val hπ hπ' hφf ⟨hc, hgl, hgg⟩ ha hb hfac, hzi, hπ.2 _ hh _ ha, hπ'.2 _ hb _ hh']
    simp only [ContinuousLinearMap.comp_assoc]
  · funext q
    obtain ⟨c, ζ⟩ := q
    show (QR k r z z').indicator (fun q => Phi k r z z' μsec π π' φ q.1 (muZ k r μsec q.2)) (c, ζ) = φ (c, ζ)
    by_cases hq : (c, ζ) ∈ QR k r z z'
    · rw [Set.indicator_of_mem hq]
      have hζ : Tz k r z * Tz k r z' < Complex.normSq ζ := hq.2
      have hzm : zetaL k r z z' (Fin.last r) (muZ k r μsec ζ) = ζ := NFRadRedA.zeta_muZ hz hz' hsec hζ
      have hmg : muZ k r μsec ζ ∈ Glev k r (Fin.last r) := by
        obtain ⟨hu, hfix⟩ := NFRadRedA.muZ_uwb hsec hζ
        exact ⟨hu, fun a _ => hfix a⟩
      have hmgg : 0 < GGl k r z z' (muZ k r μsec ζ) := by
        unfold GGl
        rw [hzm]
        linarith
      have hdom : (c, muZ k r μsec ζ) ∈ DomR k r z z' := ⟨hq.1, hmg, hmgg⟩
      have hf1 : muZ k r μsec ζ = 1 * muZ k r μsec (zetaL k r z z' (Fin.last r) (muZ k r μsec ζ)) * 1 := by
        rw [hzm, Matrix.one_mul, Matrix.mul_one]
      show Phi k r z z' μsec π π' φ c (muZ k r μsec ζ) = φ (c, ζ)
      rw [phi_val hπ hπ' hφf hdom one_mem_uwset_of_vec one_mem_uwset_of_vec hf1, hzm, hπ.1, hπ'.1]
      ext v
      simp
    · rw [Set.indicator_of_notMem hq, hφ0 _ hq]
end Formalism.FourierDecayAlt.P.NFRadRedS
