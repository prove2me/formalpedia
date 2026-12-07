-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.StepZero.card_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:29.586122+00:00
-- url     : https://prove2.me/submissions/dae6e912-43dc-4e82-9835-e448897d996a

import Mathlib
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
import Definitions.hex_ec.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianLatticeChartFamilyFamOk
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianLatticeChartFamilyLawBasis
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeMovePreservingLocalParts
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d0.hex_b6.Thm_GlobalTheory_FramedForms_deco_smul
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_2e.hex_22.Thm_GlobalTheory_Mem_Col2_stepY_eq_one
import Theorems.hex_0a.hex_be.Thm_GlobalTheory_TestLat_WeylLocal_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.StepZero
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.HLatOps
open scoped ComplexOrder
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  {y : Ys X n} {β : Type} [Fintype β] [DecidableEq β] {Λ : β → LevFam X.E X.K n SG} {Θ : β → LevQFam X.E X.K n Q}
  (pref : DecoF X.E n ST SG Q → Prop) (lam : X.Tau → DomWeight n) {Λ₀ : LevFam X.E X.K n SG}
namespace GlobalTheory.Mem.Col2.StepZero
theorem _root_.solution (hy : ∀ N, y.ys N = {∅}) (hΛ : ∀ b, Λ b = Λ₀) (hΘ : ∀ b, Θ b = LevQFam.top X.E X.K n Q) (b : β)
    (p : (stepY ST y β Λ Θ pref).D b) :
    Nat.card (MulAction.stabilizer ((stepY ST y β Λ Θ pref).G b) p) =
      Nat.card (MulAction.stabilizer (FormG Λ₀) p.1.1.deco) := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun g => ⟨down pref hΛ b g.1, (deco_smul pref hΛ b g.1 p).symm.trans (congrArg (fun q => q.1.1.deco) g.2)⟩) ⟨?_, ?_⟩)
  · intro g g' h
    have h1 : g.1.1 = g'.1.1 := congrArg (fun a => a.1.1) h
    have h2 : (g.1⁻¹ * g'.1) = 1 := stepY_eq_one y β Λ Θ pref b _ p (g⁻¹ * g').2 (by
      show g.1.1⁻¹ * g'.1.1 = 1
      rw [h1, inv_mul_cancel])
    exact Subtype.ext (inv_mul_eq_one.1 h2)
  · intro g₀
    obtain ⟨g, h1, h2⟩ := exists_lift pref hy hΛ hΘ b p p g₀.1 g₀.2
    exact ⟨⟨g, h2⟩, Subtype.ext h1⟩
end GlobalTheory.Mem.Col2.StepZero
