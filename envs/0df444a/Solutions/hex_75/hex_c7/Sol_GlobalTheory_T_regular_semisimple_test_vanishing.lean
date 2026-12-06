-- Prove2me | solution 1 for GlobalTheory.T.regular_semisimple_test_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:23:31.259006+00:00
-- url     : https://prove2.me/submissions/65c457b0-96be-4525-9e21-962d77dfc143

import Mathlib
import Definitions.hex_1f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTestVanishing
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTestVanishingStatement
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_f6.hex_15.Thm_GlobalTheory_AdelicU_splitEquiv_ratLoc
import Theorems.hex_32.hex_30.Thm_GlobalTheory_AutFunCompare_HA_ext
import Theorems.hex_3b.hex_62.Thm_GlobalTheory_LocAtTopology_secondCountable_localField
import Theorems.hex_b9.hex_dc.Thm_GlobalTheory_LocAtTopology_t2Space_of_nonarchimedeanLocalField
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ab.hex_e9.Thm_GlobalTheory_Orb_IsRegSS_commute
import Theorems.hex_43.hex_7d.Thm_GlobalTheory_Orb_IsTestFin_isFinFamily
import Theorems.hex_dd.hex_c8.Thm_GlobalTheory_Orb_SplitAt_idem_mem
import Theorems.hex_95.hex_8c.Thm_GlobalTheory_Orb_conv_mem_SB
import Theorems.hex_b7.hex_d2.Thm_GlobalTheory_Orb_hasQuotInt_map
import Theorems.hex_ef.hex_0c.Thm_GlobalTheory_Orb_integrable_descend
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_Orb_isHermND_gram
import Theorems.hex_d7.hex_cf.Thm_GlobalTheory_Orb_isMulCommutative_cent_GL
import Theorems.hex_31.hex_15.Thm_GlobalTheory_Orb_isProperOrbit_GL
import Theorems.hex_f3.hex_ea.Thm_GlobalTheory_RadicalOrb_conj_mem
import Theorems.hex_10.hex_2e.Thm_GlobalTheory_RadicalOrb_exists_twist_eq
import Theorems.hex_65.hex_ee.Thm_GlobalTheory_RadicalOrb_isClosedEmbedding_mul
import Theorems.hex_7f.hex_c0.Thm_GlobalTheory_RadicalOrb_mul_comm_of_mem
import Theorems.hex_8f.hex_7c.Thm_GlobalTheory_RadicalOrb_mul_mul_eq_zero
import Theorems.hex_5f.hex_be.Thm_GlobalTheory_RadicalOrb_mul_val
import Theorems.hex_ba.hex_95.Thm_GlobalTheory_RadicalOrb_twist_val
import Theorems.hex_e5.hex_88.Thm_GlobalTheory_T_levi_idempotent_splitting
import Theorems.hex_3e.hex_08.Thm_GlobalTheory_T_quotientIntegral_eq_zero_of_normalised_coset_integrals
import Theorems.hex_5b.hex_01.Thm_GlobalTheory_T_type_function_constant_term_vanish_split_place
import Theorems.hex_98.hex_19.Thm_GlobalTheory_TwistLocal_conj_map_facts
import Theorems.hex_d4.hex_e5.Thm_GlobalTheory_TwistLocal_haar_vanish_transfer
import Theorems.hex_4e.hex_ce.Thm_GlobalTheory_TwistLocal_idem_conj_radical
import Theorems.hex_43.hex_00.Thm_GlobalTheory_TypesFactor_hasQuotInt_integrand_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Lemmas
omit [NumberField E]
end Lemmas
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (bc stabGL GLint princ cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
section Group
variable (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v)
end Group
end GlobalTheory.AdelicU
end
end
section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Orbital
variable {H : Type} [Group H]
end Orbital
end GlobalTheory.Orb
end
end
section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Orbital
variable {H : Type} [Group H]
variable [MeasurableSpace H]
variable {dh : Measure H} {γ : H} {dt : Measure (cent γ)} {f f' : H → ℂ} {c c' : ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
omit [MeasurableSpace H]
end Orbital
end GlobalTheory.Orb
end
end
section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Orbital
variable {H : Type} [Group H]
end Orbital
end GlobalTheory.Orb
end
end
section
open MeasureTheory GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil
namespace GlobalTheory.RadicalOrb
variable {k : Type} [Field k] {r : ℕ}
theorem integral_twist [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [MeasurableSpace (GL (Fin r) k)] [BorelSpace (GL (Fin r) k)]
    {ε : Matrix (Fin r) (Fin r) k} (hε : ε * ε = ε) {N : Subgroup (GL (Fin r) k)}
    (hN : ∀ g, g ∈ N ↔ ε * (g.1 - 1) * (1 - ε) = g.1 - 1) (f : GL (Fin r) k → ℂ)
    (hf : ∀ (ν : Measure N) [ν.IsHaarMeasure] (x y : GL (Fin r) k), ∫ u : N, f (x * u * y) ∂ν = 0)
    {γ : GL (Fin r) k} (hγ : IsRegSS γ.1) (hγε : γ.1 * ε = ε * γ.1) (dn : Measure N) [dn.IsHaarMeasure]
    (x : GL (Fin r) k) : ∫ n : N, f (((n : GL (Fin r) k) * x)⁻¹ * γ * (n * x)) ∂dn = 0 := by
  haveI : T2Space k := GlobalTheory.LocAtTopology.t2Space_of_nonarchimedeanLocalField k
  haveI : SecondCountableTopology k := GlobalTheory.LocAtTopology.secondCountable_localField k
  have hNc : IsClosed (N : Set (GL (Fin r) k)) := by
    have : (N : Set (GL (Fin r) k)) = {g | ε * (g.1 - 1) * (1 - ε) = g.1 - 1} := Set.ext fun g => hN g
    rw [this]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  haveI : LocallyCompactSpace N := hNc.locallyCompactSpace
  have hg' : γ⁻¹.1 * ε = ε * γ⁻¹.1 := (Commute.units_inv_left (u := γ) hγε).eq
  have hmem : ∀ n ∈ N, γ⁻¹ * n⁻¹ * γ * n ∈ N := fun n hn => by
    have := conj_mem hN hg' (inv_mem hn)
    rw [inv_inv] at this
    exact mul_mem this hn
  have hcore : ∀ Z, ε * Z * (1 - ε) = Z → Z - γ⁻¹.1 * Z * γ.1 = 0 → Z = 0 := fun Z hZ h => by
    have h1 : Z = γ⁻¹.1 * Z * γ.1 := sub_eq_zero.1 h
    have h2 : Z * γ.1 = γ.1 * Z := by
      calc Z * γ.1 = (γ.1 * γ⁻¹.1) * Z * γ.1 := by rw [Units.mul_inv, one_mul]
        _ = γ.1 * (γ⁻¹.1 * Z * γ.1) := by simp only [mul_assoc]
        _ = γ.1 * Z := by rw [← h1]
    have h3 : Z * ε = ε * Z := hγ.commute h2 hγε.symm
    rw [← hZ, ← h3, mul_assoc, mul_sub, mul_one, hε, sub_self, mul_zero]
  let ψ : N →* N :=
    { toFun := fun n => ⟨γ⁻¹ * (n : GL (Fin r) k)⁻¹ * γ * n, hmem n n.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => by
        refine Subtype.ext (Units.ext ((sub_left_inj (a := (1 : Matrix (Fin r) (Fin r) k))).1 ?_))
        simp only [Subgroup.coe_mul]
        rw [twist_val hε hN hγε (mul_mem a.2 b.2), mul_val hε hN (hmem _ a.2) (hmem _ b.2),
          twist_val hε hN hγε a.2, twist_val hε hN hγε b.2, mul_val hε hN a.2 b.2]
        noncomm_ring }
  have hψ : ∀ n : N, ((ψ n : N) : GL (Fin r) k) = γ⁻¹ * (n : GL (Fin r) k)⁻¹ * γ * n := fun n => rfl
  have hψc : Continuous ψ := by
    change Continuous fun n : N => (⟨γ⁻¹ * (n : GL (Fin r) k)⁻¹ * γ * n, hmem n n.2⟩ : N)
    exact Continuous.subtype_mk (by fun_prop) _
  have hinj : Function.Injective ψ := by
    intro a b h
    have h1 := congrArg (fun u : N => (u : GL (Fin r) k).1 - 1) h
    simp only [hψ, twist_val hε hN hγε a.2, twist_val hε hN hγε b.2] at h1
    have hZ : ε * (a.1.1 - b.1.1) * (1 - ε) = a.1.1 - b.1.1 := by
      have ha := (hN _).1 a.2
      have hb := (hN _).1 b.2
      calc ε * (a.1.1 - b.1.1) * (1 - ε) = ε * (a.1.1 - 1) * (1 - ε) - ε * (b.1.1 - 1) * (1 - ε) := by
            noncomm_ring
        _ = _ := by rw [ha, hb]; abel
    have := hcore _ hZ (by rw [← sub_eq_zero] at h1; rw [← h1]; noncomm_ring)
    exact Subtype.ext (Units.ext (sub_eq_zero.1 this))
  have hsurj : Function.Surjective ψ := by
    intro m
    obtain ⟨X, hX, hXY⟩ := exists_twist_eq hε hγ hγε hcore ((hN _).1 m.2)
    have hXX := mul_mul_eq_zero (A := 1) hε hX hX (by rw [one_mul, mul_one])
    rw [mul_one] at hXX
    let u : GL (Fin r) k := ⟨1 + X, 1 - X, by noncomm_ring; rw [hXX]; simp, by noncomm_ring; rw [hXX]; simp⟩
    have hu : u ∈ N := (hN u).2 (by simp only [u, add_sub_cancel_left]; exact hX)
    refine ⟨⟨u, hu⟩, Subtype.ext (Units.ext ((sub_left_inj (a := (1 : Matrix (Fin r) (Fin r) k))).1 ?_))⟩
    rw [hψ, twist_val hε hN hγε hu]
    simp only [u, add_sub_cancel_left]
    exact hXY
  have hopen : IsOpenMap ψ := MonoidHom.isOpenMap_of_sigmaCompact ψ hsurj hψc
  let hom := (Equiv.ofBijective ψ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hψc hopen
  let e : N ≃ₜ* N :=
    { toMulEquiv := MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩
      continuous_toFun := hom.continuous_toFun
      continuous_invFun := hom.continuous_invFun }
  have he : ∀ n : N, ((e n : N) : GL (Fin r) k) = γ⁻¹ * (n : GL (Fin r) k)⁻¹ * γ * n := fun n => rfl
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  haveI : (dn.map e).IsHaarMeasure := MulEquiv.isHaarMeasure_map dn e.toMulEquiv e.continuous e.symm.continuous
  calc ∫ n : N, f (((n : GL (Fin r) k) * x)⁻¹ * γ * (n * x)) ∂dn
      = ∫ n : N, f (x⁻¹ * γ * ((e n : N) : GL (Fin r) k) * x) ∂dn := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
        simp only [he]
        congr 1
        group
    _ = ∫ u : N, f (x⁻¹ * γ * u * x) ∂(dn.map e) := (hemb.integral_map (fun u : N => f (x⁻¹ * γ * u * x))).symm
    _ = 0 := hf _ _ _
end GlobalTheory.RadicalOrb
end
section
open MeasureTheory GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil
open GlobalTheory.RadicalOrb
theorem GlobalTheory.RadicalOrb.hasQuotInt_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r : ℕ) [MeasurableSpace (GL (Fin r) k)] [BorelSpace (GL (Fin r) k)] (μ : Measure (GL (Fin r) k)) [μ.IsHaarMeasure] (ε : Matrix (Fin r) (Fin r) k) (N : Subgroup (GL (Fin r) k)), ε * ε = ε → (∀ g, g ∈ N ↔ ε * (g.1 - 1) * (1 - ε) = g.1 - 1) → ∀ f : GL (Fin r) k → ℂ, Continuous f → HasCompactSupport f → (∀ (ν : Measure N) [ν.IsHaarMeasure] (x y : GL (Fin r) k), ∫ u : N, f (x * u * y) ∂ν = 0) → ∀ γ : GL (Fin r) k, IsRegSS γ.1 → γ.1 * ε = ε * γ.1 → ∀ b : GL (Fin r) k → ℂ, Continuous b → LeftInv (cent γ) b → LeftInv N b → ∀ (dt : Measure (cent γ)) [dt.IsHaarMeasure], HasQuotInt (cent γ) dt μ (fun x => b x * f (x⁻¹ * γ * x)) 0 := by
  intro k _ _ _ _ r _ _ μ _ ε N hε hN f hf hfc hnv γ hγ hγε b hb hbT hbN dt _
  haveI : T2Space k := GlobalTheory.LocAtTopology.t2Space_of_nonarchimedeanLocalField k
  haveI : SecondCountableTopology k := GlobalTheory.LocAtTopology.secondCountable_localField k
  have hTε : ∀ t ∈ cent γ, t.1 * ε = ε * t.1 := fun t ht =>
    hγ.commute (congrArg Units.val (mem_cent.1 ht)) hγε.symm
  have hTc : IsMulCommutative (cent γ) := isMulCommutative_cent_GL hγ
  haveI : dt.IsMulRightInvariant := ⟨fun g => by
    have : (fun x : cent γ => x * g) = (fun x => g * x) := funext fun x => hTc.is_comm.comm x g
    rw [this, map_mul_left_eq_self]⟩
  have hNc : IsClosed (N : Set (GL (Fin r) k)) := by
    have : (N : Set (GL (Fin r) k)) = {g | ε * (g.1 - 1) * (1 - ε) = g.1 - 1} := Set.ext fun g => hN g
    rw [this]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  haveI : LocallyCompactSpace N := hNc.locallyCompactSpace
  let dn : Measure N := Measure.haar
  haveI : dn.IsMulRightInvariant := ⟨fun g => by
    have : (fun x : N => x * g) = (fun x => g * x) :=
      funext fun x => Subtype.ext (mul_comm_of_mem hε hN x.2 g.2)
    rw [this, map_mul_left_eq_self]⟩
  have hφi : LeftInv (cent γ) (fun x => b x * f (x⁻¹ * γ * x)) := fun t ht x => by
    simp only [hbT t ht x]
    exact congrArg _ (leftInv_conjFn le_rfl f t ht x)
  have hφc : Continuous (fun x => b x * f (x⁻¹ * γ * x)) := hb.mul (hf.comp (by fun_prop))
  obtain ⟨C, hC, h0⟩ := isProperOrbit_GL hγ _ hfc
  have hint : Integrable (descend (cent γ) (fun x => b x * f (x⁻¹ * γ * x))) (quotMeas (cent γ) dt μ) :=
    integrable_descend (isClosed_cent γ) hφi hφc hC fun x hx =>
      h0 x (subset_tsupport f (right_ne_zero_of_mul hx))
  refine ⟨hint, ?_⟩
  refine GlobalTheory.T.quotientIntegral_eq_zero_of_normalised_coset_integrals (GL (Fin r) k) (cent γ) N (isClosed_cent γ) hNc hTc
    (fun t ht n hn => conj_mem hN (hTε t ht) hn) (isClosedEmbedding_mul hε hN (isClosed_cent γ) hTε) μ dt dn _ hφc.measurable hφi hint
    fun x => ?_
  · have e : ∀ n : N, b ((n : GL (Fin r) k) * x) * f (((n : GL (Fin r) k) * x)⁻¹ * γ * (n * x)) =
        b x * f (((n : GL (Fin r) k) * x)⁻¹ * γ * (n * x)) := fun n => by rw [hbN _ n.2 x]
    simp only [e]
    rw [integral_const_mul, integral_twist hε hN f hnv hγ hγε dn x, mul_zero]
end
section
open MeasureTheory GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.weightedOrbitalIntegral_GL_zero_of_radical_integrals : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r : ℕ) [MeasurableSpace (GL (Fin r) k)] [BorelSpace (GL (Fin r) k)] (μ : Measure (GL (Fin r) k)) [μ.IsHaarMeasure] (ε : Matrix (Fin r) (Fin r) k) (N : Subgroup (GL (Fin r) k)), ε * ε = ε → (∀ g, g ∈ N ↔ ε * (g.1 - 1) * (1 - ε) = g.1 - 1) → ∀ f : GL (Fin r) k → ℂ, Continuous f → HasCompactSupport f → (∀ (ν : Measure N) [ν.IsHaarMeasure] (x y : GL (Fin r) k), ∫ u : N, f (x * u * y) ∂ν = 0) → ∀ γ : GL (Fin r) k, IsRegSS γ.1 → γ.1 * ε = ε * γ.1 → ∀ b : GL (Fin r) k → ℂ, Continuous b → LeftInv (cent γ) b → LeftInv N b → ∀ (dt : Measure (cent γ)) [dt.IsHaarMeasure], HasQuotInt (cent γ) dt μ (fun x => b x * f (x⁻¹ * γ * x)) 0 := by
  first | exact @GlobalTheory.RadicalOrb.hasQuotInt_zero | exact GlobalTheory.RadicalOrb.hasQuotInt_zero | (intros; apply GlobalTheory.RadicalOrb.hasQuotInt_zero <;> assumption)
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open scoped Matrix
noncomputable section
namespace GlobalTheory.TwistLocal
set_option maxHeartbeats 1600000
theorem weighted_orbital_vanish : GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic.TypeConstTermVanish → ∀ (D : D7) (V : HSp D) (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V) (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ), IsTestFin T U μf ff → ∀ v : T.S, (μf v).IsHaarMeasure → ∀ (γ : GF V) (ε : Matrix (Fin V.rank) (Fin V.rank) D.host.E), IsRegSS γ.1.1 → ε * ε = ε → γ.1.1 * ε = ε * γ.1.1 → 0 < ε.rank → ε.rank < V.rank → GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors.NoFixed (T.τ v) (GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors.radical (ResF v.1) V.rank ε.rank) → ∀ b : GLoc D.sp.cm.sig V.gram v → ℂ, Continuous b → LeftInv (cent (proj D.sp.cm.sig V.gram v (rat V γ))) b → (∀ g, ε.map (T.frame v).emb * ((splitHom D.sp.cm.sig V.gram (T.frame v).emb g).1 - 1) * (1 - ε.map (T.frame v).emb) = (splitHom D.sp.cm.sig V.gram (T.frame v).emb g).1 - 1 → ∀ x, b (g * x) = b x) → ∀ (dt : Measure (cent (proj D.sp.cm.sig V.gram v (rat V γ)))) [dt.IsHaarMeasure], HasQuotInt (cent (proj D.sp.cm.sig V.gram v (rat V γ))) dt (μf v) (fun x => b x * ff v (x⁻¹ * proj D.sp.cm.sig V.gram v (rat V γ) * x)) 0 := by
  intro hT D V T U μf ff hf v hμ γ ε hγ hεε hγε ha0 har hnf b hb hbL hbN dt _
  letI := GlobalTheory.LocalData.complRel v.1
  haveI := GlobalTheory.LocalData.isLocalField v.1
  have he_apply : ∀ g, (((T.frame v).equiv g : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) =
      (((T.frame v).basis⁻¹ : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) *
        ((splitHom D.sp.cm.sig V.gram (T.frame v).emb g : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) * (((T.frame v).basis : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) := fun g => by
    have : (T.frame v).equiv g = (T.frame v).basis⁻¹ * splitHom D.sp.cm.sig V.gram (T.frame v).emb g * (T.frame v).basis :=
      splitEquivIn_apply (T.frame v).cm (T.frame v).herm (T.frame v).emb (T.frame v).basis g
    rw [this, Units.val_mul, Units.val_mul]
  haveI : SecondCountableTopology (GL (Fin V.rank) (Fv D.host.F v.1)) :=
    (T.frame v).equiv.symm.toHomeomorph.isEmbedding.secondCountableTopology

  obtain ⟨e, he⟩ : ∃ e, (T.frame v).equiv = e := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, (T.frame v).basis = β := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, (T.frame v).emb = τ := ⟨_, rfl⟩
  rw [he, hβ, hτ] at he_apply
  rw [hτ] at hbN
  obtain ⟨hεε', hrank, hreg0, hcε0, hcond⟩ := conj_map_facts τ β ε γ.1.1 hεε hγε hγ
  have hsplit : ((splitHom D.sp.cm.sig V.gram τ (proj D.sp.cm.sig V.gram v (rat V γ)) : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) = γ.1.1.map τ := by
    rw [proj_ratEmb]; exact splitEquiv_ratLoc (T.frame v).cm (T.frame v).herm τ γ
  have hγval : ((e (proj D.sp.cm.sig V.gram v (rat V γ)) : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) = ((β⁻¹ : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) * γ.1.1.map τ * (β : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) :=
    (he_apply _).trans (congrArg (fun X => ((β⁻¹ : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) * X * (β : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1))) hsplit)
  have hreg : IsRegSS ((e (proj D.sp.cm.sig V.gram v (rat V γ)) : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) := by rw [hγval]; exact hreg0
  have hcε : ((e (proj D.sp.cm.sig V.gram v (rat V γ)) : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) * (((β⁻¹ : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) * ε.map τ * (β : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1))) = (((β⁻¹ : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) * ε.map τ * (β : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1))) * ((e (proj D.sp.cm.sig V.gram v (rat V γ)) : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) := by
    rw [hγval]; exact hcε0
  obtain ⟨g₀, hg₀⟩ := idem_conj_radical (Fv D.host.F v.1) V.rank _ hεε' ε.rank hrank
  obtain ⟨h, hh, hffv⟩ := hf.2.1 v
  have hφ : conv (μf v) (T.idem μf v) h ∈ CcLoc D.sp.cm.sig V.gram v :=
    conv_mem_SB ((T.frame v).idem_mem _ _) hh
  obtain ⟨H, hHc, hHmem, ν, hν, hν0⟩ := GlobalTheory.T.type_function_constant_term_vanish_split_place hT D V v.1 (T.frame v) ε.rank ha0 har (T.W v) (T.τ v)
    (T.irred v) hnf (μf v) _ hφ (ff v) (Or.inr hffv) g₀
  rw [he] at hHmem
  obtain ⟨N, hNmem⟩ : ∃ N : Subgroup (GL (Fin V.rank) (Fv D.host.F v.1)), ∀ x, x ∈ N ↔ e.symm x ∈ H :=
    ⟨H.comap (e.symm : GL (Fin V.rank) (Fv D.host.F v.1) →* GLoc D.sp.cm.sig V.gram v), fun x => Iff.rfl⟩
  have hN_iff : ∀ x : GL (Fin V.rank) (Fv D.host.F v.1), x ∈ N ↔ (((β⁻¹ : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) * ε.map τ * (β : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1))) * ((x : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) - 1) * (1 - (((β⁻¹ : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) * ε.map τ * (β : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)))) = (x : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) - 1 := fun x => by
    rw [hNmem, hHmem, e.apply_symm_apply]
    exact (hg₀ x).symm
  have hNc : IsClosed (N : Set (GL (Fin V.rank) (Fv D.host.F v.1))) := by
    have : (N : Set (GL (Fin V.rank) (Fv D.host.F v.1))) = e.symm ⁻¹' (H : Set (GLoc D.sp.cm.sig V.gram v)) := Set.ext hNmem
    rw [this]; exact hHc.preimage e.symm.continuous
  have hHN : ∀ x, e x ∈ N ↔ x ∈ H := fun x => by rw [hNmem, e.symm_apply_apply]
  haveI := hν
  have hvan := haar_vanish_transfer e H N hNc hHN (ff v) ν hν0
  have hffmem : ff v ∈ CcLoc D.sp.cm.sig V.gram v := hf.isFinFamily.1 v
  have hfc : Continuous fun x => ff v (e.symm x) := hffmem.1.continuous.comp e.symm.continuous
  have hfcs : HasCompactSupport fun x => ff v (e.symm x) := hffmem.2.comp_homeomorph e.symm.toHomeomorph
  have hcent : ∀ x, e x ∈ cent (e (proj D.sp.cm.sig V.gram v (rat V γ))) ↔ x ∈ cent (proj D.sp.cm.sig V.gram v (rat V γ)) := fun x => by
    rw [mem_cent, mem_cent, ← map_mul, ← map_mul, e.injective.eq_iff]
  have hb'c : Continuous fun x => b (e.symm x) := hb.comp e.symm.continuous
  have hb'L : LeftInv (cent (e (proj D.sp.cm.sig V.gram v (rat V γ)))) fun x => b (e.symm x) := fun t ht g => by
    show b (e.symm (t * g)) = b (e.symm g)
    rw [map_mul]
    exact hbL _ ((hcent _).1 (by rwa [e.apply_symm_apply])) _
  have hb'N : LeftInv N fun x => b (e.symm x) := fun n hn g => by
    show b (e.symm (n * g)) = b (e.symm g)
    rw [map_mul]
    refine hbN _ ?_ _
    have h1 := (hN_iff n).1 hn
    have h2 := he_apply (e.symm n)
    rw [e.apply_symm_apply] at h2
    rw [h2] at h1
    exact (hcond _).1 h1
  haveI : ((μf v).map e).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map (μf v) e
  haveI : (dt.map (subEquiv e hcent)).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map dt (subEquiv e hcent)
  have key := GlobalTheory.T.weightedOrbitalIntegral_GL_zero_of_radical_integrals (Fv D.host.F v.1) V.rank ((μf v).map e) _ N hεε' hN_iff (fun x => ff v (e.symm x)) hfc hfcs
    hvan (e (proj D.sp.cm.sig V.gram v (rat V γ))) hreg hcε (fun x => b (e.symm x)) hb'c hb'L hb'N (dt.map (subEquiv e hcent))
  have hcomm : ∀ t t' : cent (proj D.sp.cm.sig V.gram v (rat V γ)), (t : GLoc D.sp.cm.sig V.gram v) * t' = t' * t := by
    intro t t'
    have hc : ∀ t : cent (proj D.sp.cm.sig V.gram v (rat V γ)), ((e t : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) * ((e (proj D.sp.cm.sig V.gram v (rat V γ)) : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) =
        ((e (proj D.sp.cm.sig V.gram v (rat V γ)) : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) * ((e t : GL (Fin V.rank) (Fv D.host.F v.1)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v.1)) := fun t => by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, mem_cent.1 t.2]
    apply e.injective
    rw [map_mul, map_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    exact IsRegSS.commute hreg (hc t) (hc t')
  haveI : dt.IsMulRightInvariant := ⟨fun g => by
    have : (fun x : cent (proj D.sp.cm.sig V.gram v (rat V γ)) => x * g) = fun x => g * x := funext fun x => Subtype.ext (hcomm x g)
    rw [this]; exact map_mul_left_eq_self dt g⟩
  have hleft : LeftInv (cent (e (proj D.sp.cm.sig V.gram v (rat V γ))))
      (fun x => b (e.symm x) * ff v (e.symm (x⁻¹ * e (proj D.sp.cm.sig V.gram v (rat V γ)) * x))) := fun t ht g => by
    show b (e.symm (t * g)) * ff v (e.symm ((t * g)⁻¹ * e (proj D.sp.cm.sig V.gram v (rat V γ)) * (t * g))) =
      b (e.symm g) * ff v (e.symm (g⁻¹ * e (proj D.sp.cm.sig V.gram v (rat V γ)) * g))
    have h1 : b (e.symm (t * g)) = b (e.symm g) := hb'L t ht g
    have h2 : (t * g)⁻¹ * e (proj D.sp.cm.sig V.gram v (rat V γ)) * (t * g) = g⁻¹ * (t⁻¹ * (e (proj D.sp.cm.sig V.gram v (rat V γ)) * t)) * g := by group
    rw [h1, h2, ← mem_cent.1 ht, inv_mul_cancel_left]
  have := ((hasQuotInt_map e hcent (isClosed_cent _) dt (μf v) hleft 0).1).1 key
  convert this using 2 with x
  show _ = b (e.symm (e x)) * ff v (e.symm ((e x)⁻¹ * e (proj D.sp.cm.sig V.gram v (rat V γ)) * e x))
  rw [← map_inv, ← map_mul, ← map_mul, e.symm_apply_apply, e.symm_apply_apply]
end GlobalTheory.TwistLocal
end
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.weightedOrbitalIntegral_typeTest_vanish : GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic.TypeConstTermVanish → ∀ (D : D7) (V : HSp D) (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V) (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ), IsTestFin T U μf ff → ∀ v : T.S, (μf v).IsHaarMeasure → ∀ (γ : GF V) (ε : Matrix (Fin V.rank) (Fin V.rank) D.host.E), IsRegSS γ.1.1 → ε * ε = ε → γ.1.1 * ε = ε * γ.1.1 → 0 < ε.rank → ε.rank < V.rank → GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors.NoFixed (T.τ v) (GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors.radical (ResF v.1) V.rank ε.rank) → ∀ b : GLoc D.sp.cm.sig V.gram v → ℂ, Continuous b → LeftInv (cent (proj D.sp.cm.sig V.gram v (rat V γ))) b → (∀ g, ε.map (T.frame v).emb * ((splitHom D.sp.cm.sig V.gram (T.frame v).emb g).1 - 1) * (1 - ε.map (T.frame v).emb) = (splitHom D.sp.cm.sig V.gram (T.frame v).emb g).1 - 1 → ∀ x, b (g * x) = b x) → ∀ (dt : Measure (cent (proj D.sp.cm.sig V.gram v (rat V γ)))) [dt.IsHaarMeasure], HasQuotInt (cent (proj D.sp.cm.sig V.gram v (rat V γ))) dt (μf v) (fun x => b x * ff v (x⁻¹ * proj D.sp.cm.sig V.gram v (rat V γ) * x)) 0 := by
  first | exact @GlobalTheory.TwistLocal.weighted_orbital_vanish | exact GlobalTheory.TwistLocal.weighted_orbital_vanish | (intros; apply GlobalTheory.TwistLocal.weighted_orbital_vanish <;> assumption)
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
namespace GlobalTheory.TypesFactor
theorem typesFactor_vanish : GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic.TypeConstTermVanish → ∀ (D : D7) (V : HSp D) (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V) (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ), IsTestFin T U μf ff → (∀ v, (μf v).IsHaarMeasure) → GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors.HypH (k := fun v : T.S => ResF v.1) T.τ → ∀ (Φ : WittFrame V) (u : SV (wittIndex V)) (γ : GF V), u ≠ 0 → IsRegSS γ.1.1 → rat V γ ∈ Φ.levi D.sp.cm (AF D.host.F) {u} → ∀ C : GA D V → ℂ, Continuous C → LeftInv (cent (rat V γ)) C → (∀ hW : GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.IsIsotropic V (Φ.sub u), LeftInv (NA (IsoFlag.single hW)) C) → ∀ (dg : Measure (∀ v : T.S, GLoc D.sp.cm.sig V.gram v)) [dg.IsHaarMeasure] (dt : Measure (cent (projAt D.sp.cm.sig V.gram T.S (rat V γ)))) [dt.IsHaarMeasure], HasQuotInt (cent (projAt D.sp.cm.sig V.gram T.S (rat V γ))) dt dg (fun x => C (embAt D.sp.cm.sig V.gram T.S x) * ∏ v : T.S, ff v ((x v)⁻¹ * proj D.sp.cm.sig V.gram v (rat V γ) * x v)) 0 := by
  intro hTC D V T U μf ff hff hHaar hH Φ u γ hu hγ hlevi C hC hCi hCN dg _ dt _
  classical
  obtain ⟨ε, hW, hε2, hεpos, hεlt, hεγ, hεN⟩ := GlobalTheory.T.levi_idempotent_splitting D V Φ u hu
  obtain ⟨v₀, hv₀⟩ := hH ε.rank hεpos hεlt
  have hfin := hff.isFinFamily.1
  exact hasQuotInt_integrand_zero (isCMExt_host D) (isHermND_gram V) T.S v₀ hγ ff
    (fun v => (hfin v).1.continuous) (fun v => (hfin v).2) (μf v₀) hC hCi
    (fun g => ε.map (T.frame v₀).emb * ((splitHom D.sp.cm.sig V.gram (T.frame v₀).emb g).1 - 1) *
      (1 - ε.map (T.frame v₀).emb) = (splitHom D.sp.cm.sig V.gram (T.frame v₀).emb g).1 - 1)
    (fun g hg y => hCN hW _ (hεN v₀ (T.frame v₀).emb g hg) y)
    (fun bf hbc hbi hbn ds _ => (GlobalTheory.T.weightedOrbitalIntegral_typeTest_vanish hTC D V T U μf ff hff v₀ (hHaar v₀) γ ε hγ hε2 (hεγ γ hlevi) hεpos hεlt
      hv₀ bf hbc hbi hbn ds).2) dg dt
end GlobalTheory.TypesFactor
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
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic.TypeConstTermVanish → ∀ (D : D7) (V : HSp D) (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V) (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ), IsTestFin T U μf ff → (∀ v, (μf v).IsHaarMeasure) → GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors.HypH (k := fun v : T.S => ResF v.1) T.τ → ∀ (Φ : WittFrame V) (u : SV (wittIndex V)) (γ : GF V), u ≠ 0 → IsRegSS γ.1.1 → rat V γ ∈ Φ.levi D.sp.cm (AF D.host.F) {u} → ∀ C : GA D V → ℂ, Continuous C → LeftInv (cent (rat V γ)) C → (∀ hW : GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.IsIsotropic V (Φ.sub u), LeftInv (NA (IsoFlag.single hW)) C) → ∀ (dg : Measure (∀ v : T.S, GLoc D.sp.cm.sig V.gram v)) [dg.IsHaarMeasure] (dt : Measure (cent (projAt D.sp.cm.sig V.gram T.S (rat V γ)))) [dt.IsHaarMeasure], HasQuotInt (cent (projAt D.sp.cm.sig V.gram T.S (rat V γ))) dt dg (fun x => C (embAt D.sp.cm.sig V.gram T.S x) * ∏ v : T.S, ff v ((x v)⁻¹ * proj D.sp.cm.sig V.gram v (rat V γ) * x v)) 0 := by
  first | exact @GlobalTheory.TypesFactor.typesFactor_vanish | exact GlobalTheory.TypesFactor.typesFactor_vanish | (intros; apply GlobalTheory.TypesFactor.typesFactor_vanish <;> assumption)
