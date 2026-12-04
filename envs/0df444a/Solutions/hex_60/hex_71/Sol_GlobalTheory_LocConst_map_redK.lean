-- Prove2me | solution 1 for GlobalTheory.LocConst.map_redK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:30:03.25858+00:00
-- url     : https://prove2.me/submissions/3a3162c9-1183-456a-8715-bcb863db29a5

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_be.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentConstantTermVanishStatement
import Definitions.hex_fa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsParabolicIsotropicFlagStabilizerSplitPlaceStatement
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_d3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentUnipotentIntegralVanishSplitPlace
import Theorems.hex_bc.hex_3c.Thm_GlobalTheory_LocConst_resEquiv_residue
import Theorems.hex_74.hex_22.Thm_GlobalTheory_AdelicU_coe_stabLocEquiv
import Theorems.hex_75.hex_90.Thm_GlobalTheory_AdelicU_splitRed_val
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_c4.Thm_GlobalTheory_Member_LatSelfDual_selfDual
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocConst
open ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.LocConst
theorem _root_.solution (s : SplitAt σ J L v) (g : GLoc σ J v) (hg : g ∈ stabLoc σ J L v)
    (hE : s.equiv g ∈ GlobalTheory.SplitWeil.KO (Fv F v) (Fin n)) :
    Matrix.GeneralLinearGroup.map (resEquiv v : 𝓀[Fv F v] →+* ResF v)
      (GlobalTheory.LocGL.redK (Fv F v) (Fin n) ⟨s.equiv g, hE⟩) = s.red ⟨g, hg⟩ := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h1 := GlobalTheory.LocGL.redK_apply (k := Fv F v) (⟨s.equiv g, hE⟩ : GlobalTheory.SplitWeil.KO (Fv F v) (Fin n)) i j
  have h2 := splitRed_val s.cm s.herm s.selfDual s.isBasis ⟨g, hg⟩
  have h3 := coe_stabLocEquiv s.cm s.herm s.selfDual s.isBasis ⟨g, hg⟩ i j
  calc _ = resEquiv v ((GlobalTheory.LocGL.redK (Fv F v) (Fin n) ⟨s.equiv g, hE⟩ : Matrix (Fin n) (Fin n) 𝓀[Fv F v]) i j) := rfl
    _ = IsLocalRing.residue _ ((stabLocEquiv s.cm s.herm s.selfDual s.isBasis ⟨g, hg⟩ : Matrix _ _ _) i j) := by
      rw [h1, resEquiv_residue]
      exact congrArg _ (Subtype.ext h3.symm)
    _ = _ := by
      change _ = ((splitRed s.cm s.herm s.selfDual s.isBasis ⟨g, hg⟩ : GL (Fin n) (ResF v)) :
        Matrix (Fin n) (Fin n) (ResF v)) i j
      rw [h2]; rfl
end GlobalTheory.LocConst
