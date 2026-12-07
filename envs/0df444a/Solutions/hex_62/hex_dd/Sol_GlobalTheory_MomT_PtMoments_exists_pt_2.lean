-- Prove2me | solution 2 for GlobalTheory.MomT.PtMoments.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:41:13.856956+00:00
-- url     : https://prove2.me/submissions/fbccabc6-0da7-4ad9-ac82-99f6dc72bf4e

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
namespace GlobalTheory.MomT.PtMoments
theorem _root_.solution {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)} (hδ : δ ≠ 0) (τ : X.Tau)
    {m : Matrix (Fin b) (Fin a) D.host.E}
    (hm : δ • TaylorLogMetric.embV D (TaylorLogMetric.tor0 D cc δ) m ∈ TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) (s.lat N) (s.lat N')) :
    ∃ x ∈ per (ambOf s B χ cD) N N', mat s x = m := by
  rw [(GlobalTheory.T.fieldIso_lattices_form_taylor_correspond D X s cc δ B χ cD a b hs).1] at hm
  obtain ⟨x, hx, h⟩ := hm
  refine ⟨x, hx, ?_⟩
  funext i j
  have h1 : δ * s.σ₀ (X.emb τ (x (Pi.single j 1) i)) = δ * TaylorLogMetric.embT D (s.iT τ) (m i j) := congrFun (congrFun (congrFun h τ) i) j
  rw [hs.1] at h1
  exact (TaylorLogMetric.embT D (s.iT τ)).injective (mul_left_cancel₀ hδ h1)
end GlobalTheory.MomT.PtMoments
