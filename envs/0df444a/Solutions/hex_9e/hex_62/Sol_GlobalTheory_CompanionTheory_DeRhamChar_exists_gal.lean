-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DeRhamChar.exists_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:51:17.658883+00:00
-- url     : https://prove2.me/submissions/0cfd5030-f23b-4c4a-a11e-7817be51a1ae

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_75.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneNotMemFilOne
import Definitions.hex_34.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterInducedTiedSix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DeRhamChar
open Module GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.DeRhamChar
theorem _root_.solution (K : FinExt l) {LL : Type} [Field LL] [Algebra ℚ_[l] LL] (τ : ↥K.1 →ₐ[ℚ_[l]] LL)
    (σ σ' : LL →ₐ[ℚ_[l]] Om l) (h : σ.comp τ = K.1.val) (h' : σ'.comp τ = K.1.val) :
    ∃ g : ↥(GK K), ∀ x, (g : GQ l) (σ x) = σ' x := by
  letI : Algebra LL (Om l) := σ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ_[l] LL (Om l) := .of_algebraMap_eq fun x => (σ.commutes x).symm
  haveI : Normal ℚ_[l] (Om l) := IsAlgClosure.normal ℚ_[l] (Om l)
  let g₀ : Om l →ₐ[ℚ_[l]] Om l := σ'.liftNormal (Om l)
  have hg₀ : ∀ x, g₀ (σ x) = σ' x := fun x => AlgHom.liftNormal_commutes σ' (Om l) x
  let g : GQ l := AlgEquiv.ofBijective g₀ (Algebra.IsAlgebraic.algHom_bijective g₀)
  refine ⟨⟨g, ?_⟩, hg₀⟩
  rw [GK, IntermediateField.mem_fixingSubgroup_iff]
  intro c hc
  have h1 : σ (τ ⟨c, hc⟩) = c := DFunLike.congr_fun h ⟨c, hc⟩
  have h2 : σ' (τ ⟨c, hc⟩) = c := DFunLike.congr_fun h' ⟨c, hc⟩
  change g₀ c = c
  rw [← h1, hg₀, h1, h2]
end GlobalTheory.CompanionTheory.DeRhamChar
