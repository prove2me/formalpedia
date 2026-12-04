-- Prove2me | solution 1 for Formalism.L2.Ker.thIndEq_ambOf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:06:54.34851+00:00
-- url     : https://prove2.me/submissions/1636dd88-45c1-4b68-a4df-a6a8c5ef4941

import Mathlib
import Definitions.hex_b5.hex_e0.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPAmbOf
import Definitions.hex_72.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_Outright
import Definitions.hex_59.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_GMConjTranspose
import Definitions.hex_d5.hex_51.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThIndEqAmbOfOf
import Theorems.hex_68.hex_8d.Thm_Formalism_L2_Ker_ambOf_conj
import Theorems.hex_f7.hex_bb.Thm_Formalism_L2_Ker_eqLaw_ambOf
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions
variable {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
namespace Formalism.L2.Ker
theorem _root_.solution (hT : ThIndOfEq) {σ₀ : X.K →+* ℂ} (hN : NatOk s cc δ χ cD σ₀) {a b : ℕ} (ha : Even a) (hb : Even b)
    (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) {D' : ℕ} (hD : 0 < D') (hLa : (ambOf s B χ cD : Amb X).LaHyp a b Sall) :
    (ambOf s B χ cD : Amb X).ThIndEq a b Sall D' :=
  hT X _ a b Sall D' (ambOf_conj s B χ cD hN.2.2.2.2.2.1) hD hLa (eqLaw_ambOf s B χ cD hN ha hb)
end Formalism.L2.Ker
