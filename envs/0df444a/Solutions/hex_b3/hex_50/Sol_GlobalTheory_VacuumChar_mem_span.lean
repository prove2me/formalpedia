-- Prove2me | solution 1 for GlobalTheory.VacuumChar.mem_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:21.21438+00:00
-- url     : https://prove2.me/submissions/887225ad-5995-4352-b3dd-97b161d473ba

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_fe.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGeneratedStatement
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevelStatement
import Definitions.hex_d0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanHeisenbergTranslatesOfVacuumStatement
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolutionStatement
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPQContinuousCharacterEqDetPowProdStatement
import Definitions.hex_37.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactActsOnRealVacuaByDetPowers
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_99.hex_c9.Thm_GlobalTheory_FockTranslate_isFockVacAt_sum
import Theorems.hex_69.hex_ea.Thm_GlobalTheory_LatFinMod_latO_finite_mod
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_LatVac_latO_selfDual_approx_sign
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_PlaceModel_inv_smul_nsmul
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_SplitScalar_symplOH_add_left
import Theorems.hex_90.hex_cc.Thm_GlobalTheory_SplitScalar_symplOH_add_right
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self
import Theorems.hex_9d.hex_c1.Thm_GlobalTheory_T_completedHomLattice_finitelyGenerated
import Theorems.hex_5b.hex_5c.Thm_GlobalTheory_T_completedHomLattice_multiple_mem_open_level
import Theorems.hex_75.hex_89.Thm_GlobalTheory_T_mem_span_heisenberg_translates_of_vacuum
import Theorems.hex_89.hex_b4.Thm_GlobalTheory_T_symplecticAdelicForm_biadditive_alternating_rational
import Theorems.hex_0c.hex_dd.Thm_GlobalTheory_VacUnique_vacUniqueO
import Theorems.hex_f2.hex_de.Thm_GlobalTheory_VacuumChar_mem_finPts
import Theorems.hex_b1.hex_b0.Thm_GlobalTheory_VacuumChar_theta_heis
import Theorems.hex_27.hex_3b.Thm_GlobalTheory_VacuumChar_vac_ne_zero
import Theorems.hex_85.hex_bd.Thm_GlobalTheory_WeilVacMove_norm_periodic
import Theorems.hex_03.hex_22.Thm_GlobalTheory_exists_normalise_meanSquare_of_cocompact
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VacuumChar
variable {D : D7}
variable {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
end GlobalTheory.VacuumChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VacuumChar
variable {D : D7}
variable {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem vac_line (kS : S.SigOK) (kT : T.SigOK) (hS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ))
    (hT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) (dS : IsSelfDualC S ΛS) (dT : IsSelfDualC T ΛT) {f₀ f : WO S T → ℂ}
    (h₀ : IsVacO ψ θ S T sS sT ΛS ΛT f₀) (hf : f ∈ realVac h₀.1 h₀.2.inf fun τ => cplxO (sS τ) (sT τ))
    (hl : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f) : ∃ c : ℂ, f = c • f₀ := by
  by_cases f0 : f = 0
  · exact ⟨0, by rw [f0, zero_smul]⟩
  obtain ⟨i1, i2, i3, i4, i5, K, hK, hcov⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  let _ : MeasurableSpace (WO S T) := measMx _ _
  have : BorelSpace (WO S T) := ⟨rfl⟩
  obtain ⟨-, c, hc⟩ := GlobalTheory.exists_normalise_meanSquare_of_cocompact (WO S T) (ratL T S) K hK hcov f hf.1.cont f0
    (GlobalTheory.WeilVacMove.norm_periodic h₀.1 hf.1)
  have hcf := Submodule.smul_mem _ c hf
  have h1 : IsVacO ψ θ S T sS sT ΛS ΛT (c • f) := ⟨h₀.1, h₀.2.inf, hcf.1,
    ⟨fun u hu => by rw [GlobalTheory.SplitScalar.heisO_smul, hl.1 u hu],
      fun e he u hu h => by rw [GlobalTheory.SplitScalar.heisO_smul, hl.2 e he u hu h]⟩, hcf.2, h₀.2.norm.1,
    fun p hp => hc p.1 p.2 hp.1 hp.2.1 hp.2.2⟩
  obtain ⟨u, -, hu⟩ := GlobalTheory.VacUnique.vacUniqueO D ψ θ h₀.1 h₀.2.inf S T sS sT kS kT hS hT ΛS ΛT dS dT f₀ _ h₀ h1
  have c0 : c ≠ 0 := fun e => vac_ne_zero h1 (by rw [e, zero_smul])
  exact ⟨c⁻¹ * u, by rw [mul_smul, ← hu, inv_smul_smul₀ c0]⟩
end GlobalTheory.VacuumChar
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacuumChar
variable {D : D7}
variable {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
set_option maxHeartbeats 1000000
theorem solution (kS : S.SigOK) (kT : T.SigOK) (hS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ))
    (hT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) (dS : IsSelfDualC S ΛS) (dT : IsSelfDualC T ΛT) {f₀ f : WO S T → ℂ}
    (h₀ : IsVacO ψ θ S T sS sT ΛS ΛT f₀) (hf : f ∈ realVac h₀.1 h₀.2.inf fun τ => cplxO (sS τ) (sT τ)) :
    f ∈ Submodule.span ℂ (Set.range fun x : finPts S T => heisO ψ S T x f₀) := by
  have hψ := h₀.1
  have hθ := h₀.2.inf
  obtain ⟨h1, -, h3⟩ := GlobalTheory.LatVac.latO_selfDual_approx_sign D ψ S T ΛS ΛT hψ dS dT
  have hfin := GlobalTheory.LatFinMod.latO_finite_mod D S T ΛS ΛT dS.1.fg dT.1.fg fun _ => True
  have hlev := (GlobalTheory.T.completedHomLattice_multiple_mem_open_level D S T ΛS ΛT dS dT (GlobalTheory.T.completedHomLattice_finitelyGenerated D S T ΛS ΛT dS dT)).1
  have hinf := fun u => GlobalTheory.SplitScalar.latO_fin (u := u) (S := S) (T := T) (LS := (ΛS : Set (Fin S.rank → D.host.E)))
    (LT := (ΛT : Set (Fin T.rank → D.host.E)))
  let M := realVac hψ hθ fun τ => cplxO (sS τ) (sT τ)
  have hline := fun f (hf : f ∈ M) => vac_line kS kT hS hT dS dT (f := f) h₀ hf
  have hf : f ∈ M := hf
  have hM : f₀ ∈ M := ⟨h₀.2.theta, h₀.2.fock⟩
  have hne := vac_ne_zero h₀
  have hlat := h₀.2.lat
  generalize latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True) = Λ
    at h1 h3 hfin hlev hinf hline hlat
  let ρ : finPts S T → M →ₗ[ℂ] M := fun x => (GlobalTheory.SplitScalar.heisL ψ S T x).restrict fun f hf =>
    ⟨theta_heis hψ hf.1 x.2, fun τ => by
      have := fock_heis hψ hθ hf.1 (hf.2 τ) 1 x.2
      rwa [one_smul] at this⟩
  have hρ : ∀ x v, ((ρ x v : M) : WO S T → ℂ) = heisO ψ S T x v := fun _ _ => rfl
  let e : M := ⟨f₀, hM⟩
  have hsq : ∀ x a : WO S T, ψ (symplOH S T x a) ^ 2 = ψ (symplO S T x a) := fun x a => by
    rw [sq, ← AddChar.map_add_eq_mul, GlobalTheory.SplitScalar.symplOH_add_self]
  have key := GlobalTheory.T.mem_span_heisenberg_translates_of_vacuum (finPts S T) M (fun x y => ψ (symplOH S T x y)) ρ (Λ.addSubgroupOf (finPts S T)) e
    (fun x y z => by
      rw [← AddChar.map_add_eq_mul, ← GlobalTheory.SplitScalar.symplOH_add_left]; rfl)
    (fun x y z => by
      rw [← AddChar.map_add_eq_mul, ← GlobalTheory.SplitScalar.symplOH_add_right]; rfl)
    (fun x => by
      have : symplO S T x x = 0 := (GlobalTheory.T.symplecticAdelicForm_biadditive_alternating_rational D S T).2.2.2.1 x
      simp only [symplOH, this, mul_zero, AddChar.map_zero_eq_one])
    (fun v => Subtype.ext (GlobalTheory.SplitScalar.heisO_zero ψ S T v))
    (fun x y v => Subtype.ext (GlobalTheory.SplitScalar.heisO_heisO ψ S T x y v))
    (fun x => by
      rw [AddSubgroup.mem_addSubgroupOf, h1 x x.2]
      exact ⟨fun h a ha => (hsq _ _).trans (h a ha), fun h a ha => (hsq _ _).symm.trans (h ⟨a, hinf a ha⟩ ha)⟩)
    (fun N hN x => by
      refine ⟨⟨incA D (N : D.host.E)⁻¹ • (x : WO S T), ?_⟩, Subtype.ext ?_⟩
      · funext i j
        have : infPart D (x.1 i j) = 0 := congrFun (congrFun (mem_finPts.1 x.2) i) j
        show infPart D (_ * x.1 i j) = 0
        rw [RingHom.map_mul, this, mul_zero]
      · show N • (incA D (N : D.host.E)⁻¹ • (x : WO S T)) = x
        rw [smul_comm, GlobalTheory.PlaceModel.inv_smul_nsmul S T hN])
    (fun N hN => by
      obtain ⟨R, hR, h⟩ := hfin N hN
      refine ⟨Subtype.val ⁻¹' R, hR.preimage Subtype.val_injective.injOn, fun t ht => ?_⟩
      obtain ⟨r, hr, u, hu, e⟩ := h t ht
      refine ⟨t - N • ⟨u, hinf u hu⟩, ?_, ⟨u, hinf u hu⟩, hu, (sub_add_cancel _ _).symm⟩
      show (t : WO S T) - N • u ∈ R
      rwa [e, add_sub_cancel_right])
    (fun h => hne (congrArg Subtype.val h))
    (fun u hu => by
      obtain ⟨ε, -, h⟩ := h3 f₀ hlat u hu
      exact ⟨ε, Subtype.ext (h f₀ hlat)⟩)
    (fun u hu => Subtype.ext (hlat.1 u hu))
    (fun v hv => by
      have hv1 : ∀ u ∈ Λ, heisO ψ S T u f₀ = f₀ → heisO ψ S T u v = v := fun u hu h => by
        have := congrArg Subtype.val (hv ⟨u, hinf u hu⟩ hu 1 (Subtype.ext (h.trans (one_smul ℂ f₀).symm)))
        rwa [one_smul] at this
      obtain ⟨c, hc⟩ := hline v v.2 ⟨fun u hu => hv1 _ (Λ.nsmul_mem hu 2) (hlat.1 u hu),
        fun e he u hu h => hv1 u hu (hlat.2 e he u hu h)⟩
      exact ⟨c, Subtype.ext hc⟩)
    ⟨f, hf⟩ (by
      obtain ⟨U, hU, h⟩ := hf.1.level
      obtain ⟨N, hN, h'⟩ := hlev U hU
      exact ⟨N, hN, fun u hu => Subtype.ext (h _ (h' u hu) (N • u).2)⟩)
  have := Submodule.apply_mem_span_image_of_mem_span M.subtype key
  rwa [← Set.range_comp] at this
