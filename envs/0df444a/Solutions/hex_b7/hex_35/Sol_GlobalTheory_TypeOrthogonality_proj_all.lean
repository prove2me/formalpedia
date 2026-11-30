-- Prove2me | solution 1 for GlobalTheory.TypeOrthogonality.proj_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:24:52.046053+00:00
-- url     : https://prove2.me/submissions/88f46260-f77a-48ce-8068-4a1f2b06caec

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Theorems.hex_4d.hex_e0.Thm_GlobalTheory_TypeOrthogonality_rt_rt_inv
import Theorems.hex_66.hex_80.Thm_GlobalTheory_TypeOrthogonality_rt_of_mem_fixN
import Theorems.hex_42.hex_7e.Thm_GlobalTheory_TypeOrthogonality_fixN_mono
import Theorems.hex_2f.hex_74.Thm_P2M_GlobalTheory_TypeOrthogonality_fixN_mono__5bc5624c302e
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_TypeOrthogonality_rt_mem_fixN
import Theorems.hex_ef.hex_3d.Thm_GlobalTheory_TypeOrthogonality_proj_unique
import Theorems.hex_16.hex_52.Thm_GlobalTheory_TypeOrthogonality_proj_level
import Theorems.hex_e7.hex_d6.Thm_GlobalTheory_TypeOrthogonality_inv_mem_cong
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypeOrthogonality
open ComplexConjugate NumberField Formalism.L2 ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GQ L n) W} {B : (GAf L n → W) →ₗ⋆[ℂ] (GAf L n → W) →ₗ[ℂ] ℂ}
namespace GlobalTheory.TypeOrthogonality
theorem _root_.solution (hB : Good ρ B) (hfin : ∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ
      {f | f ∈ NG.AFall L n ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g}))
    {U : Submodule ℂ (GAf L n → W)} (hU : NG.IsSubrep ρ U) (u : GAf L n → W) (hu : u ∈ NG.AFall L n ρ) :
    ∃ p ∈ U, ∀ w ∈ U, B (u - p) w = 0 := by
  obtain ⟨N, hN, huN⟩ := hu.2
  have huN' : u ∈ fixN L n W N := huN
  obtain ⟨p, hp, hpu⟩ := proj_level hB hfin hU hN u
  refine ⟨p, hp.1, fun w hw => ?_⟩
  obtain ⟨M, hM, hwM⟩ := (hU.le hw).2
  have hwM' : w ∈ fixN L n W M := hwM
  have hK : 0 < N * M := Nat.mul_pos hN hM
  obtain ⟨q, hq, hqu⟩ := proj_level hB hfin hU hK u
  have hSK : U ⊓ fixN L n W (N * M) ≤ NG.AFall L n ρ := fun x hx => hU.le hx.1

  have hqN : q ∈ fixN L n W N := by
    intro κ hκ g
    have hrq : NG.rt L n κ q ∈ U ⊓ fixN L n W (N * M) := ⟨hU.stable κ q hq.1, rt_mem_fixN hq.2 hκ.1⟩
    have key : ∀ w' ∈ U ⊓ fixN L n W (N * M), B (u - NG.rt L n κ q) w' = 0 := by
      intro w' hw'
      have hw'' : NG.rt L n κ⁻¹ w' ∈ U ⊓ fixN L n W (N * M) :=
        ⟨hU.stable _ w' hw'.1, rt_mem_fixN hw'.2 (inv_mem_cong hκ)⟩
      have e1 : u - NG.rt L n κ q = NG.rt L n κ (u - q) := by
        rw [map_sub, rt_of_mem_fixN huN' hκ]
      have huq : u - q ∈ NG.AFall L n ρ := (NG.AFall L n ρ).sub_mem hu (hU.le hq.1)
      rw [e1, ← rt_rt_inv κ w', (hB _ huq _ (hSK hw'')).2.2 κ]
      exact hqu _ hw''
    have := proj_unique hB hSK hrq hq key hqu
    exact congrFun this g
  have hSN : U ⊓ fixN L n W N ≤ NG.AFall L n ρ := fun x hx => hU.le hx.1
  have hqp : q = p := proj_unique hB hSN (show q ∈ U ⊓ fixN L n W N from ⟨hq.1, hqN⟩) hp
    (fun w' hw' => hqu w' ⟨hw'.1, fixN_mono hw'.2⟩) hpu
  rw [← hqp]
  exact hqu w ⟨hw, fixN_mono' hwM'⟩
end GlobalTheory.TypeOrthogonality
