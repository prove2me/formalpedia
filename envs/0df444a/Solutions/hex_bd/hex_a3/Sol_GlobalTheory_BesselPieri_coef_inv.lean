-- Prove2me | solution 1 for GlobalTheory.BesselPieri.coef_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:25:43.169931+00:00
-- url     : https://prove2.me/submissions/e399db64-5fbd-45fe-b548-efa0e70eb7a6

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_20.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselSumStatement
import Definitions.hex_bb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionLocalityInvariantFactorFiniteSumStatement
import Definitions.hex_51.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapDecayStatement
import Definitions.hex_17.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirrorDecomposition_HpkRowEsI
import Definitions.hex_d8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselGap
import Theorems.hex_23.hex_e0.Thm_GlobalTheory_BesselPieri_gg_mul
import Theorems.hex_40.hex_43.Thm_GlobalTheory_BesselPieri_one_N
import Theorems.hex_0a.hex_c6.Thm_GlobalTheory_BesselPieri_one_UW
import Theorems.hex_a3.hex_b0.Thm_GlobalTheory_BesselPieri_herm_iso
import Theorems.hex_ff.hex_9f.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uw_inv
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_BesselPsi_uw_inv
import Theorems.hex_87.hex_ef.Thm_P2M_PI_MirrorSection__n_inv_2b0268f7044c
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.BesselPieri
namespace GlobalTheory.BesselPieri
theorem _root_.solution {k r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Mx k r → Matrix ι ι ℂ} {Γ : Matrix ι ι ℂ}
    {d : ℕ} (hρ : IsFRep ρ Γ d) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) {om om' : ι → ℂ}
    (h1 : ∀ g ∈ Formalism.QuantumDeterminants.Sset k r D.z, ρ g *ᵥ om = om) (h2 : ∀ g ∈ Formalism.QuantumDeterminants.Sset k r D.z', ρ g *ᵥ om' = om')
    {γ : Mx k r} (hγ : γ ∈ GG k r) (p : B.SS k r) (hp : D.inSS p) :
    Formalism.QuantumDeterminants.herm Γ (ρ (B.sgs p γ) *ᵥ om') om = Formalism.QuantumDeterminants.herm Γ (ρ γ *ᵥ om') om := by
  obtain ⟨hh, hn, hh', hn'⟩ := hp
  obtain ⟨-, -, -, hmul, hiso, -⟩ := hρ
  have hi := PI.MirrorSection₂.uw_inv hh
  have ni := PI.MirrorSection₂.n_inv hn
  have ha : (Matrix.of p.1.1)⁻¹ * (Matrix.of p.1.2)⁻¹ ∈ GG k r := gg_mul hi.1 ni.1
  have e1 := h1 _ ⟨_, hi, _, ni, rfl⟩
  have e2 : ρ (Matrix.of p.2.1) *ᵥ om' = om' := h2 _ ⟨_, hh', 1, one_N k r, (Matrix.mul_one _).symm⟩
  have e3 : ρ (Matrix.of p.2.2) *ᵥ om' = om' := h2 _ ⟨1, one_UW k r _, _, hn', (Matrix.one_mul _).symm⟩
  unfold B.sgs
  rw [hmul _ (gg_mul (gg_mul ha hγ) hn'.1) _ hh'.1, hmul _ (gg_mul ha hγ) _ hn'.1, hmul _ ha _ hγ,
    ← mulVec_mulVec, e2, ← mulVec_mulVec, e3, ← mulVec_mulVec]
  conv_lhs => rw [← e1]
  exact herm_iso (hiso _ ha) _ _
end GlobalTheory.BesselPieri
