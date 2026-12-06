-- Prove2me | solution 1 for GlobalTheory.BigDat.mapV_mem_latV_of_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:18.200044+00:00
-- url     : https://prove2.me/submissions/6b2b483a-d7dc-49d0-a284-a285f818d8d9

import Mathlib
import Definitions.hex_6b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenPtSubset
import Definitions.hex_8f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartAlgebraMapLiftV
import Theorems.hex_1d.hex_c2.Thm_GlobalTheory_BigDat_symplO_cA_smul
import Theorems.hex_d8.hex_e6.Thm_P2M_GlobalTheory_BigDat_symplO_zero_right__50f92a2cf7ed
import Theorems.hex_59.hex_7c.Thm_GlobalTheory_BigDat_isHalf_smul_self
import Theorems.hex_a0.hex_82.Thm_GlobalTheory_BigDat_smul_of_isHalf
import Theorems.hex_a0.hex_a4.Thm_GlobalTheory_BigDat_at_of_mixHalf
import Theorems.hex_8c.hex_9c.Thm_GlobalTheory_BigDat_map_infPart_of_isHalf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_df.hex_28.Thm_GlobalTheory_BigDat_symp_eq
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_LatVac_mem_of_char
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ce.hex_2d.Thm_GlobalTheory_RouteCoords_symp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA skewGram mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.BigDat
open GlobalTheory GlobalTheory.BigDat
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {i j : ℕ}
namespace GlobalTheory.BigDat
theorem _root_.solution (e : Num G i j) (Γ : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.Geo G i j) (hW : Γ.V.J = (1 : D.host.E) • (spW G i j).gram)
    (hWW : Γ.W.J = skewGram (spV G i j) (spV₁ G i j) e) {ψ : AddChar (AF D.host.F) ℂ} (hstd : IsStdChar D ψ (-1))
    (hS : IsSelfDualC (negSp (spW G i j)) (G.Λ (.grid (i + 1) (j + 1))))
    (hT : IsSelfDualC (spV G i j) (G.Λ (.grid i (j + 1)))) (v : Pl D.host.F) {a : AE D}
    (ha1 : a * algebraMap (AF D.host.F) (AE D) (GlobalTheory.LatVac.liftV v 1) = a) (hcc : cA D a * cA D a = cA D a)
    (hc1 : cA D a * algebraMap (AF D.host.F) (AE D) (GlobalTheory.LatVac.liftV v 1) = cA D a) (hfc : finPart D (cA D a) ∈ intAE D)
    {x : Pt G i j} (hx : x ∈ mixHalf e a)
    (hψ : ∀ y ∈ latPt e v, y ∈ mixHalf e (cA D a) → ψ (sympPt Γ x y) = 1) : mapV e x ∈ latV G i j := by
  refine GlobalTheory.LatVac.mem_of_char hstd hS hT (map_infPart_of_isHalf v ha1 hx.1) fun l hl => ?_
  have hy : ofMaps e (cA D a • l, (0 : HomW G i j)) ∈ mixHalf e (cA D a) := by
    refine ⟨?_, ?_⟩
    · show IsHalf _ (mapV e (ofMaps e _))
      rw [mapV_ofMaps]
      exact isHalf_smul_self hcc _
    · show IsHalf _ (mapW e (ofMaps e _))
      rw [mapW_ofMaps]
      exact fun p q => mul_zero _
  have hyl : ofMaps e (cA D a • l, (0 : HomW G i j)) ∈ latPt e v := by
    refine ⟨at_of_mixHalf e v hc1 hy, ?_, ?_⟩
    · show mapV e (ofMaps e _) ∈ latV G i j
      rw [mapV_ofMaps]
      exact GlobalTheory.LatticeStable.smul_mem_latO D _ _ _ _ _ _ hfc l hl
    · show mapW e (ofMaps e _) ∈ latW G i j
      rw [mapW_ofMaps]
      exact zero_mem _
  have h := hψ _ hyl hy
  rw [symp_eq e Γ hW hWW, mapV_ofMaps, mapW_ofMaps, symplO_cA_smul, smul_of_isHalf hx.1, symplO_zero_right',
    add_zero] at h
  exact h
end GlobalTheory.BigDat
