-- Prove2me | solution 1 for Ad3P.CuspidalityAtInfinity.sph_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:33:39.987503+00:00
-- url     : https://prove2.me/submissions/2cc1ef45-58ae-4bd3-a58f-0c4252140987

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSSDB
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_8d.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphZero
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiLoc
import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_98.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QdetMemAdjSub
import Definitions.hex_03.hex_4f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FinsumOfIntegral
import Theorems.hex_2f.hex_00.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_psi_eq
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_03.hex_80.Thm_Formalism_L2_SG_Pf_psi_eq
import Theorems.hex_38.hex_7f.Thm_GlobalTheory_ActValues_psi_eq
import Theorems.hex_6b.hex_fd.Thm_GlobalTheory_CuspGL_psi_eq
import Theorems.hex_82.hex_55.Thm_GlobalTheory_Ex_FamVal_psi_eq
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_90.hex_92.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_right
import Theorems.hex_bf.hex_82.Thm_GroundTheory_Global_mem_valuationInteger_iff
import Theorems.hex_6f.hex_ee.Thm_UpperTheory_V_Af_Smo_sphDict
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
namespace Ad3P.CuspidalityAtInfinity
section Qdet
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
end Qdet
section Bridge
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
variable {V : Submodule ℂ (Ad3.G3 → ℂ)} (hV : Ad3.WhA V)
end Bridge
section Local
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
section General
open MeasureTheory GroundTheory.Automorphic.Spherical GLnLocal Iwasawa HeckeAlgebra
open scoped ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
end General
open scoped ValuativeRel
private theorem psi_eq (w : Ad3.Pl) (x : Ad3.Qv w) :
    (Circle.coeHom.compAddChar (localAdelicChar ℚ w)) x = UpperTheory.V.Af.Smo.psiL w x := rfl
private theorem hpsi0 (w : Ad3.Pl) (hg : UpperTheory.V.Af.Smo.GoodAt w (UpperTheory.V.Af.Smo.psiL w)) :
    ∀ x ∈ 𝒪[Ad3.Qv w], (Circle.coeHom.compAddChar (localAdelicChar ℚ w)) x = 1 := fun x hx => by
  rw [psi_eq]
  exact hg.1 x ((GroundTheory.Global.mem_valuationInteger_iff w x).1 hx)
end Local
section Local2
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
end Local2
section HolRepCopy
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual UpperTheory.V.Sd
open GlobalTheory.CuspRep (SmIrr Af invT finId pFin locGL finGL GA chiDet)
section Proj
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}
end Proj
end HolRepCopy
section AutOf
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Fb GlobalTheory.CuspRep
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}
end AutOf
section Form
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
variable {V : Submodule ℂ (Ad3.G3 → ℂ)} (hV : Ad3.WhA V)
end Form
section Sat
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory.CuspRep (locGL finGL)
variable {V : Submodule ℂ (Ad3.G3 → ℂ)} (hV : Ad3.WhA V)
end Sat
end Ad3P.CuspidalityAtInfinity
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
open Ad3P Ad3P.CuspidalityAtInfinity
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
namespace Ad3P.CuspidalityAtInfinity
theorem _root_.solution (w : Ad3.Pl) (hg : UpperTheory.V.Af.Smo.GoodAt w (UpperTheory.V.Af.Smo.psiL w)) (ν : (Ad3.Qv w)ˣ →* ℂˣ)
    (x : GL (Fin 3) (Ad3.Qv w)) {k : GL (Fin 3) (Ad3.Qv w)} (hk : k ∈ GlobalTheory.LFun.KGL w 3) :
    Ad3.sphW (localAdelicChar ℚ w) ν (x * k) = Ad3.sphW (localAdelicChar ℚ w) ν x := by
  have hK := (UpperTheory.V.Af.Smo.sphDict ℚ 3 w).1
  rw [← hK] at hk
  exact Spherical.sphericalWhittaker_mul_right (hpsi0 w hg) _ x hk
end Ad3P.CuspidalityAtInfinity
