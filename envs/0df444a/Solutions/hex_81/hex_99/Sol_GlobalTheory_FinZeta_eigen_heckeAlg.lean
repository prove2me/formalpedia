-- Prove2me | solution 1 for GlobalTheory.FinZeta.eigen_heckeAlg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:28:11.029654+00:00
-- url     : https://prove2.me/submissions/3c6053a0-4238-44a3-b384-176f4f558531

import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Definitions.hex_ed.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_CommensuratedOfIsOpenIsCompact
import Definitions.hex_f1.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_FinrankOE
import Definitions.hex_9b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicSphericalEigenfunctionLocalHeckeAlgebraEig
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_ba.hex_0c.Thm_GlobalTheory_AdelicU_isCompact_stabLoc
import Theorems.hex_6c.hex_c5.Thm_GlobalTheory_AdelicU_isOpen_stabLoc
import Theorems.hex_01.hex_5a.Thm_GlobalTheory_FinZeta_exists_cartan
import Theorems.hex_20.hex_bb.Thm_GlobalTheory_HeckeDual_isLattice_frameLat
import Theorems.hex_77.hex_1a.Thm_GlobalTheory_LFun_dosetInd_mul
import Theorems.hex_f0.hex_ae.Thm_GlobalTheory_LFun_fixed_of_level
import Theorems.hex_07.hex_62.Thm_GlobalTheory_LFun_heckeVec_add
import Theorems.hex_16.hex_be.Thm_GlobalTheory_LFun_heckeVec_smul
import Theorems.hex_ce.hex_3e.Thm_GlobalTheory_LFun_hecke_induction
import Theorems.hex_b8.hex_78.Thm_GlobalTheory_LFun_isEigenSys_of_heckeLin
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_93.hex_1d.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_commensurated_of_isOpen_isCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinZeta
variable {D : D7}
theorem solution : ∀ (D : D7) (V : HSp D) (J : Set (GA D V)) (χ : GA D V → ℂ) (Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))), SphOff J χ Sb → ∀ v ∉ Sb, ∀ f : GA D V → ℂ, (∀ k ∈ J, ∀ g, f (g * k) = χ k * f g) → ∀ c : HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ, (∀ w d R, Hecke₂ V J χ Sb w d R → heckeLin V R f = c w d • f) → f ∈ fixed ((rightReg ℂ (GA D V) ℂ).comp (embV V v)) (Kv V v) ∧ ∀ h ∈ Hecke ℂ (Kv V v), ∃ a : ℂ, heckeVec ((rightReg ℂ (GA D V) ℂ).comp (embV V v)) (Kv V v) h f = a • f := by
  intro D V J χ Sb hJ v hv f hf c hc
  have hfix : f ∈ fixed ((rightReg ℂ (GA D V) ℂ).comp (embV V v)) (Kv V v) :=
    GlobalTheory.LGrp.mem_fixed.2 fun k hk => funext (fixed_of_level hJ hv hf hk)
  refine ⟨hfix, fun x hx => ?_⟩
  obtain ⟨w, h, hcart⟩ := exists_cartan V v
  have hs := isEigenSys_of_heckeLin hJ hv h hfix (hc w)
  have := GlobalTheory.HeckeDual.isLattice_frameLat V
  have hK : IsCommensurated (Kv V v) := PI.UnitaryGroupMassFormula.AdIndexEq.commensurated_of_isOpen_isCompact _
    (isOpen_stabLoc D.sp.cm.sig V.gram (frameLat V) v) (isCompact_stabLoc D.sp.cm.sig V.gram (frameLat V) v)
  have hm := Formalism.UG.Final.DosetIndMem (Gv V v) (Kv V v) ℂ
  refine GlobalTheory.LFun.hecke_induction (K := Kv V v)
    (p := fun h => ∃ a : ℂ, heckeVec ((rightReg ℂ (GA D V) ℂ).comp (embV V v)) (Kv V v) h f = a • f)
    ⟨0, by simp [heckeVec]⟩ ?_ ?_ hx
  · rintro g1 hg1 g2 hg2 ⟨a1, e1⟩ ⟨a2, e2⟩
    exact ⟨a1 + a2, by rw [GlobalTheory.LFun.heckeVec_add hK _ hg1 hg2, e1, e2, add_smul]⟩
  · intro r g
    obtain ⟨k₁, hk₁, k₂, hk₂, g', a, d, u, ha, hd, hu, hg, rfl⟩ := hcart g
    refine ⟨r * c w (List.ofFn d), ?_⟩
    rw [GlobalTheory.LFun.dosetInd_mul hk₁ hk₂, GlobalTheory.LFun.heckeVec_smul hK _ r (hm g'), hs a g' d u ha hd hu hg, smul_smul]
