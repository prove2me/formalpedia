-- Prove2me | solution 2 for GlobalTheory.SeamTransport.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:41:59.562272+00:00
-- url     : https://prove2.me/submissions/f63251d4-7f19-455a-ac16-4e421ed5154e

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_ac.hex_9f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_ZeroDimA
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespond
import Theorems.hex_0e.hex_cb.Thm_GlobalTheory_SeamTransport_mem_La
import Theorems.hex_00.hex_cd.Thm_GlobalTheory_SeamTransport_sd_lat
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_SeamTransport_form_eq
import Theorems.hex_32.hex_55.Thm_GlobalTheory_SeamTransport_deriv_transport
import Theorems.hex_bb.hex_39.Thm_GlobalTheory_SeamTransport_taylor_eq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory.IdealTransport GlobalTheory.ThetaLatImage
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SeamTransport
namespace GlobalTheory.SeamTransport
theorem _root_.solution : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (a b : ℕ), s.Ok → (∀ (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (z : TaylorLogMetric.VC D a b), z ∈ TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) (s.lat N) (s.lat N') ↔ (fun τ => z (s.iT τ)) ∈ LamC (X.embC s.σ₀) δ (ambOf s B χ cD).AA N N') ∧ (∀ (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), Even a → Even b → IsSdLat N → IsSdLat N' → TaylorLogMetric.admitted D a b (s.lat N) (s.lat N')) ∧ (∀ z w : TaylorLogMetric.VC D a b, TaylorLogMetric.Hf D (TaylorLogMetric.tor0 D cc δ) z w = HV (ambOf s B χ cD).sc (fun τ => z (s.iT τ)) (fun τ => w (s.iT τ))) ∧ ∀ G : TaylorLogMetric.VC D a b → ℂ, (∀ k : ℕ, ContDiff ℂ k G) → ∀ m : DVar X.Tau a b →₀ ℕ, derivAt0 (fun z : VCx X.Tau a b => G fun τ => z (s.iT.symm τ)) m = (m.prod fun _ n => (n.factorial : ℂ)) * TaylorLogMetric.taylor D G (m.mapDomain fun v => (s.iT v.1, v.2)) := by
  intro D X s cc δ B χ cD a b hs
  refine ⟨mem_La s B χ cD hs, fun N N' ha hb hN hN' => ⟨ha, hb, sd_lat s hs N hN, sd_lat s hs N' hN'⟩, form_eq s B χ cD,
    fun G hG m => ?_⟩
  rw [deriv_transport s.iT G hG m, taylor_eq, Finsupp.prod_mapDomain_index_inj]
  intro v w h
  exact Prod.ext (s.iT.injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
end GlobalTheory.SeamTransport
