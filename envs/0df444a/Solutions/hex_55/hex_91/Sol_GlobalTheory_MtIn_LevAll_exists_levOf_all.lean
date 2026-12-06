-- Prove2me | solution 1 for GlobalTheory.MtIn.LevAll.exists_levOf_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:57:12.773675+00:00
-- url     : https://prove2.me/submissions/b44af915-813f-4342-887b-77a3417500a5

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemLevelOfLocalDepth
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_f4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleTwistRamifiedIffChosenPrimeOrConjHost
import Definitions.hex_cd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatPrimeNotMem
import Definitions.hex_fc.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevOfAll
import Theorems.hex_91.hex_a8.Thm_GlobalTheory_LevelChoices_exists_levCh
import Theorems.hex_f9.hex_cc.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_xi_inj
import Theorems.hex_96.hex_bf.Thm_GlobalTheory_Mem_Col2_RamQ_ram_iff
import Theorems.hex_b7.hex_f7.Thm_GlobalTheory_Mem_R3_Model_exists_under_of_selHalf
import Theorems.hex_46.hex_77.Thm_GlobalTheory_Mem_R3_Model_mem_vGs_iff
import Theorems.hex_5e.hex_b3.Thm_GlobalTheory_Mem_R3_ixOf_injective
import Theorems.hex_01.hex_fd.Thm_GlobalTheory_Mem_R3_ixOf_mu0F
import Theorems.hex_49.hex_82.Thm_GlobalTheory_Mem_ReadTwist_isTwist_of_reads
import Theorems.hex_c7.hex_e6.Thm_GlobalTheory_Mem_TwistPlaces_twistPlaces
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
section Reads
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E} {K : Type} [Field K] (σ : K →+* ℂ)
variable {σ}
end Reads
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
section Reads
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E} {K : Type} [Field K] (σ : K →+* ℂ)
variable {σ}
variable (σ)
end Reads
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
attribute [local instance] ColIn.finι
namespace ColIn
variable {B : Base} {X : PreX B.toPre} (I : ColIn B X)
variable {I}
end ColIn
end GlobalTheory.Mem.Col2
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtIn GlobalTheory.MtIn.LevAll
theorem solution : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px), I.Ok → SelHalf I → ∀ (U₀ : Set I.ι) (L₀ : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U₀)), LevOf X I U₀ L₀ → ∀ U : Set I.ι, ∃ L, LevOf X I U L := by
  intro X px I hI hsel U₀ L₀ hL₀ U
  classical
  have htw : ∀ a, Chr.IsTwist X.B.host I.S (I.xi a) := fun a =>
    (GlobalTheory.Mem.ReadTwist.isTwist_of_reads _ X.B.host _ _ _ (I.tup a) (I.xi a) (hI.xi_reads a)).1
  have hram := GlobalTheory.Mem.Col2.RamQ.ram_iff X px I hI
  have hQr : ∀ a, ∀ PP ∈ I.Q a, ¬ (I.xi a).UnrAt PP := fun a PP h => (hram a PP).2 (Or.inl h)
  have hpl := fun a => GlobalTheory.Mem.TwistPlaces.twistPlaces X px I hI a (hQr a)
  obtain ⟨L0, h1, h2, h3, -, h4⟩ := GlobalTheory.LevelChoices.exists_levCh X.toD7 (Top.Fr.at X I.C) (TupU I U)
    (mu0F (X := X.B.fields) (tuOf I U)) (fun t => I.xi (ixOf I U t)) (fun t => I.Q (ixOf I U t))
    (hI.xi_inj.comp (ixOf_injective I U)) (by simp only [ixOf_mu0F]; exact hI.trueColumnChoices_heckeChar_reference_eq_one)
    (fun t => (htw _).1) (fun t => (htw _).2.1) (fun t => (htw _).2.2.1)
    (fun t => (hpl _).1) (fun t => (hpl _).2)
    (fun p hp => by
      have hpp : p.Prime := by
        rcases hp with rfl | rfl
        exacts [X.B.host.pde_prime, X.B.host.pde'_prime]
      obtain ⟨𝔭, h𝔭⟩ := GlobalTheory.Mem.R3.Model.exists_under_of_selHalf I hsel p hpp
      exact ⟨𝔭, fun t PP hPP hp' => h𝔭 _ PP hPP hp'⟩)
    (fun t PP => hram _ PP)
  have hPg : L0.Pg = (X.B.primes px).vGs := by
    refine Finset.ext fun P => (h4.Pg P).trans ?_
    rw [h1]
    exact (GlobalTheory.Mem.R3.Model.mem_vGs_iff I hI P).symm
  let L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U) :=
    { L0 with
      ΛY := L₀.ΛY
      ΛW := L₀.ΛW
      ΛX := L₀.ΛX
      ΛV := L₀.ΛV
      βY := L₀.βY
      βW := L₀.βW
      βX := L₀.βX
      βV := L₀.βV }
  exact ⟨L, ⟨⟨h4.mu0, h4.eta, h4.xi, h4.xi_inj, h4.xi_base, h4.xi_fin, h4.xi_triv, h4.xi_tame, h4.Pg, h4.Q_pl,
      h4.Q_off, h4.Q_de, h4.Q_ram, h4.chi, h4.xiR, hL₀.is.βY, hL₀.is.βX, hL₀.is.βV, hL₀.is.βW⟩, h1, fun t => congrFun h2 t, hPg,
      fun t => congrFun h3 t, hL₀.beta⟩⟩
