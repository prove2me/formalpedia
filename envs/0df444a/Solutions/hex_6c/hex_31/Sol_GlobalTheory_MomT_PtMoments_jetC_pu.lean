-- Prove2me | solution 1 for GlobalTheory.MomT.PtMoments.jetC_pu
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:14:23.016485+00:00
-- url     : https://prove2.me/submissions/2ff121f6-a3c8-42f2-bdfd-60794e9d4ad7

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
import Theorems.hex_de.hex_10.Thm_GlobalTheory_MomT_Heis_calculus
import Theorems.hex_80.hex_47.Thm_GlobalTheory_T_fieldIso_lattices_form_taylor_correspond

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
variable {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
  (cD : D.what₂.Tau → ℂ) {a b : ℕ}
variable {s} (hs : s.Ok)
include hs
theorem solution (c : ℂ) (hc : c ≠ 0) (G : TaylorLogMetric.VC D a b → ℂ) (F : VCx X.Tau a b → ℂ) (hF : ∀ k : ℕ, ContDiff ℂ k F)
    (h : F = fun z => c * G (pu s z)) (m : DVar X.Tau a b →₀ ℕ) :
    jetC (ambOf s B χ cD).cD F m = c * ((m.prod fun k n => cD (s.iT k.1) ^ n) *
      ((m.prod fun _ n => (n.factorial : ℂ)) * TaylorLogMetric.taylor D G (m.mapDomain fun v => (s.iT v.1, v.2)))) := by
  have hG : G = fun w => c⁻¹ * F fun τ => w (s.iT τ) := by
    funext w
    have : pu s (fun τ => w (s.iT τ)) = w := by funext τ; simp [pu]
    rw [h]; simp only [this]; field_simp
  have hG' : ∀ k : ℕ, ContDiff ℂ k G := fun k => by
    rw [hG]
    exact contDiff_const.mul ((hF k).comp (contDiff_pi.2 fun τ => contDiff_apply ℂ _ (s.iT τ)))
  have hG2 : ∀ k : ℕ, ContDiff ℂ k fun z : VCx X.Tau a b => G (pu s z) := fun k =>
    (hG' k).comp (contDiff_pi.2 fun τ => contDiff_apply ℂ _ (s.iT.symm τ))
  have h1 := (Heis.calculus X (ambOf s B χ cD) a b).2.2.2.2.2.2.2 Unit {()} (fun _ => c) (fun _ z => G (pu s z))
    (fun _ _ => hG2) m
  simp only [Finset.sum_singleton] at h1
  rw [h, h1, jetC, ← (GlobalTheory.T.fieldIso_lattices_form_taylor_correspond D X s cc δ B χ cD a b hs).2.2.2 G hG' m]
  rfl
