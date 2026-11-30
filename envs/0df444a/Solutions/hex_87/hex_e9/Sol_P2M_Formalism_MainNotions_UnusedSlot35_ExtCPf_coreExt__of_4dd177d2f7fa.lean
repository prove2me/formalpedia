-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot35_ExtCPf_coreExt__of_4dd177d2f7fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:51:34.39594+00:00
-- url     : https://prove2.me/submissions/cdad7ac6-acff-4842-873c-c9507151e9fe

import Mathlib
import Definitions.hex_ca.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionClauses
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_8e.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionInvariantClause
import Theorems.hex_96.hex_9a.Thm_Formalism_MainNotions_UnusedSlot35_ExtCPf_map_smulO
import Theorems.hex_fb.hex_62.Thm_Formalism_MainNotions_UnusedSlot35_ExtCPf_pull_cocycle
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_b1.hex_31.Thm_Formalism_MainNotions_LiftingTheory_eisenstein_at_uniformizer
import Theorems.hex_1c.hex_f2.Thm_Formalism_MainNotions_LiftingTheory_finrank_eq_one_case_A
import Theorems.hex_07.hex_04.Thm_Formalism_MainNotions_LiftingTheory_lifta_Q_eq
import Theorems.hex_05.hex_97.Thm_Formalism_MainNotions_LiftingTheory_lifta_X_eq
import Theorems.hex_4d.hex_5c.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_N
import Theorems.hex_18.hex_a7.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_fix
import Theorems.hex_84.hex_89.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_map
import Theorems.hex_2f.hex_54.Thm_Formalism_MainNotions_LiftingTheory_lifta_interN
import Theorems.hex_1c.hex_63.Thm_Formalism_MainNotions_LiftingTheory_liftb_jl
import Theorems.hex_24.hex_0e.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_Z1D
import Theorems.hex_ea.hex_e8.Thm_Formalism_MainNotions_LiftingTheory_liftb_mx_eq
import Theorems.hex_54.hex_fb.Thm_Formalism_MainNotions_LiftingTheory_liftb_neZero
import Theorems.hex_ce.hex_68.Thm_Formalism_MainNotions_LiftingTheory_linj_map_inj
import Theorems.hex_27.hex_96.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_ring_and_module_clauses
import Theorems.hex_2f.hex_2f.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_mem_Z1D__35f357a5c68d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot35 Formalism.MainNotions.UnusedSlot35.ExtCPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA] [Algebra O RW]
    {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
namespace Formalism.MainNotions.UnusedSlot35.ExtCPf
theorem _root_.solution (W : LocWach PD LL O v n)
    (E : EtTie W RA RW inclR φR gR πA)
    (hdex : W.DelF.card = PD.p - 1 → ∃ d : O, d * (W.DelF.card : O) = 1)
    (h8 : Formalism.MainNotions.DeltaInvariantLattices.WachMaxJumpBound W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hH : Formalism.MainNotions.ElementDenominator.coreHerrExtΔ W) :
    coreExtΔ W := by
  have := liftb_neZero W
  intro hA T Tp ι π Mi hi cT cTp hJ c hc hExt k hImg
  have hs : W.s = 1 := hA.2.1
  have hp2 : PD.p ≠ 2 := hA.2.2
  have hK : W.gamK = W.gam := W.gamK_eq_one hs hp2
  have hcard : W.DelF.card = PD.p - 1 := by
    rw [(h9 T cT hs hp2).1, finrank_eq_one_case_A W hA, Nat.div_one]
  obtain ⟨d, hd⟩ := hdex hcard
  obtain ⟨e, he, hspan, hφe, hγe, x, hx, hxe⟩ := hImg
  have hses := hExt.1
  have hinj := linj_map_inj W E ι π hses
  obtain ⟨u, hu⟩ := hH hs hp2 T Tp ι π cT cTp c hc hExt e ⟨hspan, hφe, hγe⟩
  have hxb := lifta_avg_N W Tp d x hx
  have hmb : W.map π (lifta_avg W Tp d x) = ((PD.p : ℕ) : O) ^ k • e := by
    rw [lifta_avg_map, hxe]
    exact lifta_avg_fix W W.one d hd _ (fun δ _ => by rw [LinearMap.map_smul, hγe])
  have hx'N : ((u⁻¹ : Oˣ) : O) • lifta_avg W Tp d x ∈ W.NΔ Tp := (W.NΔ Tp).smul_mem _ hxb
  have hmap : W.map π (((u⁻¹ : Oˣ) : O) • lifta_avg W Tp d x) =
      (((u⁻¹ : Oˣ) : O) * ((PD.p : ℕ) : O) ^ k) • e := by
    rw [map_smulO, hmb, smul_smul]
  generalize ((u⁻¹ : Oˣ) : O) • lifta_avg W Tp d x = x' at hx'N hmap
  have h8T := h8 T Mi hi cT (liftb_jl W T Mi hi hJ)
  rw [liftb_mx_eq] at h8T
  obtain ⟨⟨y, hy, hyι⟩, ⟨z, hz, hzι⟩⟩ := h8T Tp ι π hses cTp e he hφe hγe x' hx'N.1 _ hmap
  have hzι' : W.map ι z = W.γD Tp W.gamK x' - x' := by rw [hK]; exact hzι
  have hyΔ : ∀ δ ∈ W.DelF, W.γD T δ y = y := fun δ hδ => by
    apply hinj
    rw [W.map_γ, hyι, map_sub, ← W.φγ_comm, hx'N.2 δ hδ]
  have hzΔ : ∀ δ ∈ W.DelF, W.γD T δ z = z := fun δ hδ => by
    apply hinj
    rw [W.map_γ, hzι', map_sub, ← W.γD_mul, mul_comm, W.γD_mul, hx'N.2 δ hδ]
  have hZ : (y, z) ∈ W.wachCocyclesDelta T := by
    rw [lifta_mem_Z1DΔ]
    refine ⟨?_, fun δ hδ => ⟨hyΔ δ hδ, hzΔ δ hδ⟩⟩
    rw [hK]
    exact (liftb_mem_Z1D W T y z).2 (pull_cocycle W ι hinj W.gam x' y z hyι hzι)
  obtain ⟨h9r, h9m⟩ := uniformizer_ring_and_module_clauses W h9 hA T cT
  refine ⟨y, z, hZ, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := h9r.2.2.2.2.1
    rw [eisenstein_at_uniformizer] at hw
    have hyN : W.Q ^ Mmax n Mi • y ∈ W.N T := hy
    rw [lifta_Q_eq W hs, hw, mul_pow, mul_smul] at hyN
    have h2 := (W.N T).smul_mem (((w⁻¹ : (LetA O n)ˣ) : LetA O n) ^ Mmax n Mi) hyN
    rwa [smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul] at h2
  · obtain ⟨z₁, hz₁, hzz⟩ := hz
    have hzN : z ∈ W.N T := by
      rw [← hzz]
      exact (W.N T).smul_mem _ hz₁
    exact lifta_interN W T h9r h9m z ⟨hzN, hzΔ⟩
      ⟨z₁, hz₁, by rw [← hzz, ← lifta_X_eq W hs]; rfl⟩
  · rw [hu x' _ hx'N.2 hmap y z hZ hyι hzι', ← mul_assoc, Units.mul_inv, one_mul]
end Formalism.MainNotions.UnusedSlot35.ExtCPf
