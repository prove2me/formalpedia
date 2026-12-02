-- Prove2me | solution 1 for Formalism.L2.Col.lidx_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:15:45.479005+00:00
-- url     : https://prove2.me/submissions/bc0e2e08-2a89-4a04-b697-81c0cbaa3204

import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_6d.hex_b0.Def_Formalism_SizeWindowBrackets_SBrDiv
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_61.Def_Formalism_SizeWindowBrackets_JointCSlopeExists
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Theorems.hex_0b.hex_84.Thm_Formalism_L2_Col_length_quot_map
import Theorems.hex_45.hex_a3.Thm_Formalism_L2_Col_length_map_equiv
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_ea.Thm_Formalism_HermitianLatticesTheory_indexBasic_len_add
import Theorems.hex_05.hex_5f.Thm_Formalism_L2_Col_ow_smul_def
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
open Formalism.BasicNotions (vAdd)
variable {V : Type} [AddCommGroup V] [Module K V]
namespace Formalism.L2.Col
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule (Ow w) V) (b : Module.Basis ι (Ow w) S) (bK : Module.Basis ι K V)
    (hb : ∀ i, bK i = (b i : V)) (γ : V ≃ₗ[K] V) (T : Submodule (Ow w) V)
    (hT : S.map ((γ : V →ₗ[K] V).restrictScalars (Ow w)) = T) :
    ((Module.length (Ow w) (S ⧸ (S ⊓ T).comap S.subtype)).toNat : ℤ) -
      ((Module.length (Ow w) (T ⧸ (S ⊓ T).comap T.subtype)).toNat : ℤ) =
      vAdd w (LinearMap.det (γ : V →ₗ[K] V)) := by
  classical
  have hfd : FiniteDimensional K V := Module.Finite.of_basis bK
  let G : Matrix ι ι K := LinearMap.toMatrix bK bK (γ : V →ₗ[K] V)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Ow w))
    (Finset.univ.image (fun p : ι × ι => G p.1 p.2))
  have c0 : (c : Ow w) ≠ 0 := nonZeroDivisors.coe_ne_zero c
  let cK : K := algebraMap (Ow w) K c
  have cK0 : cK ≠ 0 := fun h => c0 (algebraMap_ow_injective w (by rw [map_zero]; exact h))
  let f : V →ₗ[K] V := cK • (γ : V →ₗ[K] V)
  let g : V →ₗ[K] V := cK • (LinearMap.id : V →ₗ[K] V)
  have hfb : ∀ j, f (b j : V) ∈ S := by
    intro j
    have h1 : f (b j : V) = ∑ i, (cK * G i j) • bK i := by
      show cK • γ (b j : V) = _
      rw [← hb j, ← bK.sum_repr (γ (bK j)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hG : G i j = bK.repr (γ (bK j)) i := LinearMap.toMatrix_apply _ _ _ _ _
      rw [smul_smul, hG]
    rw [h1]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨r, hr⟩ := hc (G i j) (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
    have h2 : (cK * G i j) • bK i = r • (b i : V) := by
      rw [ow_smul_def, hr, Algebra.smul_def, hb]
    rw [h2]
    exact S.smul_mem r (b i).2
  have hf : S.map (f.restrictScalars (Ow w)) ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : x = ∑ j, (b.repr ⟨x, hx⟩ j) • (b j : V) := by
      have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    show f x ∈ S
    rw [h1, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [LinearMap.map_smul_of_tower]
    exact S.smul_mem _ (hfb j)
  have hg : S.map (g.restrictScalars (Ow w)) ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact S.smul_mem (c : Ow w) hx
  have hdγ : LinearMap.det (γ : V →ₗ[K] V) ≠ 0 := (LinearEquiv.isUnit_det' γ).ne_zero
  have hdg : LinearMap.det g = cK ^ Module.finrank K V := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hdg0 : LinearMap.det g ≠ 0 := by rw [hdg]; exact pow_ne_zero _ cK0
  have hdf : LinearMap.det f = LinearMap.det g * LinearMap.det (γ : V →ₗ[K] V) := by
    rw [hdg, LinearMap.det_smul]
  have hdf0 : LinearMap.det f ≠ 0 := by rw [hdf]; exact mul_ne_zero hdg0 hdγ
  obtain ⟨n1, hl1, hv1⟩ := length_quot_map w S b bK hb f hf hdf0
  obtain ⟨n2, hl2, hv2⟩ := length_quot_map w S b bK hb g hg hdg0
  have hv : vAdd w (LinearMap.det (γ : V →ₗ[K] V)) = (n1 : ℤ) - n2 := by
    rw [hdf, Formalism.BasicNotions.Examples₂.PlacesToy.vAdd_mul w hdg0 hdγ, hv2] at hv1
    omega
  let γR : V ≃ₗ[Ow w] V := γ.restrictScalars (Ow w)
  have hTγ : S.map (γR : V →ₗ[Ow w] V) = T := hT
  have hC : (S.map (g.restrictScalars (Ow w))).map (γR : V →ₗ[Ow w] V) =
      S.map (f.restrictScalars (Ow w)) := by
    rw [← Submodule.map_comp]
    congr 1
    ext x
    show γ (cK • x) = cK • γ x
    rw [map_smul]
  have hl3 : Module.length (Ow w) (T ⧸ (S.map (f.restrictScalars (Ow w))).comap T.subtype) = n2 := by
    rw [← hl2, ← length_map_equiv γR S (S.map (g.restrictScalars (Ow w))), hC]
    subst hT
    rfl
  have hCT : S.map (f.restrictScalars (Ow w)) ≤ T := by
    rw [← hC, ← hTγ]
    exact Submodule.map_mono hg
  have e1 := Formalism.HermitianLatticesTheory.indexBasic_len_add (S.map (f.restrictScalars (Ow w))) (S ⊓ T) S
    (le_inf hf hCT) inf_le_left
  have e2 := Formalism.HermitianLatticesTheory.indexBasic_len_add (S.map (f.restrictScalars (Ow w))) (S ⊓ T) T
    (le_inf hf hCT) inf_le_right
  rw [hl1] at e1
  rw [hl3] at e2
  have t1 : Module.length (Ow w) (↥(S ⊓ T) ⧸ (S.map (f.restrictScalars (Ow w))).comap (S ⊓ T).subtype) +
      Module.length (Ow w) (S ⧸ (S ⊓ T).comap S.subtype) ≠ ⊤ := by
    rw [← e1]; exact ENat.natCast_ne_top _
  have t2 : Module.length (Ow w) (↥(S ⊓ T) ⧸ (S.map (f.restrictScalars (Ow w))).comap (S ⊓ T).subtype) +
      Module.length (Ow w) (T ⧸ (S ⊓ T).comap T.subtype) ≠ ⊤ := by
    rw [← e2]; exact ENat.natCast_ne_top _
  obtain ⟨hx, ha⟩ := WithTop.add_ne_top.mp t1
  obtain ⟨-, ha'⟩ := WithTop.add_ne_top.mp t2
  have f1 := congrArg ENat.toNat e1
  have f2 := congrArg ENat.toNat e2
  rw [ENat.toNat_natCast, ENat.toNat_add hx ha] at f1
  rw [ENat.toNat_natCast, ENat.toNat_add hx ha'] at f2
  rw [hv]
  omega
end Formalism.L2.Col
