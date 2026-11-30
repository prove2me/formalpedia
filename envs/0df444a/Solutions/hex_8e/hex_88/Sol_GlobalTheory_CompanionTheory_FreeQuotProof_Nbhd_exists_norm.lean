-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:40:49.906693+00:00
-- url     : https://prove2.me/submissions/20c1be0c-5dbd-468f-b19b-9b7f7b300200

import Mathlib
import Definitions.hex_a9.hex_d1.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__RegularHypothesesAndConclusion_0659ccbe52365dd5
import Definitions.hex_0c.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HasAffineChartId
import Definitions.hex_70.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFreeHom
import Definitions.hex_93.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShearIsoActionProjectionStatement
import Definitions.hex_64.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemOrbitSelfStatement
import Definitions.hex_47.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrbitTransStatement
import Definitions.hex_0e.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteSetBasicOpenAffineStatement
import Definitions.hex_70.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFlatLocallyFreeAffineStatement
import Definitions.hex_98.hex_16.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFreePullbackAffineStatement
import Definitions.hex_b8.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PullbackRestrictOpenStatement
import Definitions.hex_fa.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormNotMemPrimeIffStatement
import Definitions.hex_a2.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BasicOpenNormFibreIffStatement
import Definitions.hex_1f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrbitAffineNeighbourhood
import Theorems.hex_30.hex_36.Thm_GlobalTheory_T_basic_open_norm_fibre_iff
import Theorems.hex_31.hex_c3.Thm_GlobalTheory_T_norm_not_mem_prime_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.FreeQuotProof GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.FreeQuot
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FreeQuotProof GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
variable {S : Scheme.{0}} (G X : Over S) [GrpObj G] [ModObj G X]
namespace GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
theorem _root_.solution {P D : Scheme.{0}} [IsAffine P] [IsAffine D] (v : P ⟶ D)
    (hv : FiniteFreeHom v.appTop.hom) (e : Γ(P, ⊤)) :
    ∃ N : Γ(D, ⊤), ∀ y : D, y ∈ D.basicOpen N ↔ ∀ z : P, v z = y → z ∈ P.basicOpen e := by
  letI := v.appTop.hom.toAlgebra
  have h1 : Module.Free Γ(D, ⊤) Γ(P, ⊤) := hv.1
  have h2 : Module.Finite Γ(D, ⊤) Γ(P, ⊤) := hv.2
  refine ⟨Algebra.norm Γ(D, ⊤) e, GlobalTheory.T.basic_open_norm_fibre_iff v _ e fun p => ?_⟩
  rw [GlobalTheory.T.norm_not_mem_prime_iff e p.asIdeal p.isPrime]
  constructor
  · intro h q hq
    exact h q.asIdeal q.isPrime hq
  · intro h q hq hq'
    exact h ⟨q, hq⟩ hq'
end GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
