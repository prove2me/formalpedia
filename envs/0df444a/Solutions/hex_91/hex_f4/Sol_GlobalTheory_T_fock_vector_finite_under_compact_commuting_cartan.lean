-- Prove2me | solution 1 for GlobalTheory.T.fock_vector_finite_under_compact_commuting_cartan
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:07:42.987335+00:00
-- url     : https://prove2.me/submissions/b19da72b-0710-43d9-afc6-9f9d16394456

import Mathlib
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockVectorFiniteUnderCompactCommutingCartan
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_c7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockVectorFiniteUnderCompactCommutingCartanStatement
import Theorems.hex_f9.hex_d4.Thm_GlobalTheory_DatumFock_exists_annihLin
import Theorems.hex_b0.hex_43.Thm_GlobalTheory_FockCompare_ThetaCont_infPart_eq_zero
import Theorems.hex_97.hex_e3.Thm_GlobalTheory_FockIndep_annih_theta
import Theorems.hex_b5.hex_0a.Thm_GlobalTheory_FockLevelDim_annihilation_eq
import Theorems.hex_a0.hex_6b.Thm_GlobalTheory_FockLevelDim_exists_fg_of_words
import Theorems.hex_e6.hex_db.Thm_GlobalTheory_FockLevelDim_fg_of_compact
import Theorems.hex_30.hex_45.Thm_GlobalTheory_FockLevelDim_norm_le_half
import Theorems.hex_ae.hex_d5.Thm_GlobalTheory_IsoMean_isThetaFunO_bounded
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_1a.hex_93.Thm_GlobalTheory_OrientedHeis_omO_self
import Theorems.hex_19.hex_43.Thm_GlobalTheory_OrientedHeis_theta_sm
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart
import Theorems.hex_4b.hex_e3.Thm_GlobalTheory_T_exists_common_level_compact_translates_thetaFunction
import Theorems.hex_3b.hex_15.Thm_GlobalTheory_T_weilRep_preserves_fockDegree_of_commute_cartan
import Theorems.hex_bd.hex_7f.Thm_P2M_GlobalTheory_FockCompare_continuous_pi__ec9aeee47d9b
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff ComplexOrder
namespace GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
theorem Chart.continuous_iota (h : Chart θ σ) (V W : HSp D) : Continuous (iotaW σ V W) :=
  continuous_pi fun i => continuous_pi fun j => h.cont.comp (continuous_pi fun τ =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply τ)))
end GlobalTheory.FockCompare
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff ComplexOrder
namespace GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
theorem Chart.pi_iota (h : Chart θ σ) (V W : HSp D) (z : RW V W) : piW θ V W (iotaW σ V W z) = z := by
  funext τ i j; exact h.comp _ τ
end GlobalTheory.FockCompare
end
end
section
namespace GlobalTheory.FockLevelDim
open Complex
open scoped Real Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum NumberField
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
  {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
theorem fg_vacua (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) {κ : Type}
    (b : Module.Basis κ ℝ (Fin T.rank → Fin S.rank → ℂ)) {U : AddSubgroup (WO S T)} (hU : IsOpen (U : Set (WO S T)))
    (V : Submodule ℂ (WO S T → ℂ)) (hV : V ≤ levelSub ψ S T U)
    (hv : ∀ f ∈ V, ∀ τ k, annih (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ)) (b k) f = 0) : V.FG := by
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  obtain ⟨i1, -, -, -, -, K, hK, hKc⟩ := GlobalTheory.MixModel.lattice_Mx D T.rank S.rank
  haveI : ContinuousSub (WO S T) := IsTopologicalAddGroup.to_continuousSub
  let J := GlobalTheory.VacUnique.jO S T sS sT
  have hπ := continuous_pi' hθ T S
  have hq : Continuous fun x : RW T S => omO S T (J x) x := by
    let om := LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := RW T S) (F' := ℝ)).toLinearMap ∘ₗ omO S T ∘ₗ J)
    exact om.continuous.clm_apply continuous_id
  have sk : ∀ u v, omO S T v u = -omO S T u v := fun u v => by
    have h1 := omO_self h (S := S) (T := T) (u + v)
    simp only [LinearMap.map_add, LinearMap.add_apply, omO_self h] at h1
    linarith
  let fin : WO S T → WO S T := fun n => n - iotaW σ T S (piW θ T S n)
  have hfin : Continuous fin := continuous_id.sub ((h.continuous_iota T S).comp hπ)
  have hinf : ∀ n, (fin n).map (infPart D) = 0 := fun n => by
    have hp : piW θ T S (fin n) = 0 := by
      show piW θ T S (n - iotaW σ T S (piW θ T S n)) = 0
      rw [AddMonoidHom.map_sub, h.pi_iota, sub_self]
    ext i j
    exact ThetaCont.infPart_eq_zero h _ fun τ => congrFun (congrFun (congrFun hp τ) i) j
  refine fg_of_compact V hK
    (N := fin ⁻¹' U ∩ {n | Real.exp (32 * π * |omO S T (J (piW θ T S n)) (piW θ T S n)|) < 2})
    (IsOpen.mem_nhds ((hU.preimage hfin).inter (isOpen_lt
      (Real.continuous_exp.comp (continuous_const.mul (hq.comp hπ).abs)) continuous_const)) ⟨?_, ?_⟩)
    (fun f hf => GlobalTheory.IsoMean.isThetaFunO_bounded S T ψ hψ f (hV hf).1) (fun x => ?_) ?_
  · show 0 - iotaW σ T S (piW θ T S 0) ∈ U
    rw [AddMonoidHom.map_zero, AddMonoidHom.map_zero, sub_zero]
    exact U.zero_mem
  · show Real.exp (32 * π * |omO S T (J (piW θ T S 0)) (piW θ T S 0)|) < 2
    rw [AddMonoidHom.map_zero, LinearMap.map_zero]
    simp
  · obtain ⟨γ, ⟨γ', rfl⟩, hx⟩ := hKc x
    refine ⟨_, hx, fun f hf => ?_⟩
    have e := congrArg norm ((hV hf).1.quasi γ' x)
    rw [norm_mul, hψ.1.2.1, one_mul] at e
    exact e.symm
  · rintro f hf C hC w hw n ⟨hn, hn'⟩
    have e : ‖f (w + n)‖ = ‖f (w + iotaW σ T S (piW θ T S n))‖ := by
      rw [← congrFun ((hV hf).2 _ hn (hinf n)) (w + iotaW σ T S (piW θ T S n)), heisO, norm_mul, hψ.1.2.1, one_mul,
        add_assoc]
      exact congrArg (fun u => ‖f (w + u)‖) (add_sub_cancel _ _).symm
    rw [e]
    replace hn' : Real.exp (32 * π * |omO S T (J (piW θ T S n)) (piW θ T S n)|) ≤ 2 := le_of_lt hn'
    generalize piW θ T S n = x at hn'
    refine norm_le_half (F := fun z : RW T S => f (w + iotaW σ T S z))
      ((theta_sm h (hV hf).1 w).differentiable (by simp)) x (J x) (omO S T (piW θ T S w) x)
      (omO S T (piW θ T S w) (J x)) _ C (fun s t => ?_) (fun z => hC _) ?_ hn'
    · have h1 := annihilation_eq h hψ b (hV hf).1 (hv f hf) (w + iotaW σ T S (s • x + t • J x)) x
      have h2 : fderiv ℝ (fun z : RW T S => f (w + iotaW σ T S (s • x + t • J x) + iotaW σ T S z)) 0 =
          fderiv ℝ (fun z : RW T S => f (w + iotaW σ T S z)) (s • x + t • J x) := by
        have := fderiv_comp_add_left (𝕜 := ℝ) (f := fun y : RW T S => f (w + iotaW σ T S y)) (x := 0) (s • x + t • J x)
        rw [add_zero] at this
        rw [← this]
        congr 1
        funext y
        rw [add_assoc, ← AddMonoidHom.map_add]
      rw [h2, AddMonoidHom.map_add (piW θ T S), h.pi_iota] at h1
      refine h1.trans ?_
      show π * I * (omO S T (piW θ T S w + (s • x + t • J x)) x +
        I * omO S T (piW θ T S w + (s • x + t • J x)) (J x)) * _ = _
      simp only [LinearMap.map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        omO_self h, sk (J x) x]
      push_cast
      ring
    · show f (w + iotaW σ T S 0) = 0
      rw [AddMonoidHom.map_zero, add_zero, hw]
end GlobalTheory.FockLevelDim
end
section
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
namespace GlobalTheory.FockLevelDim
theorem finiteDimensional_level_degree : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : RealMat S) (sT : RealMat T), IsStdChar D ψ (-1) → IsInfFam θ → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → ∀ (U : AddSubgroup (WO S T)), IsOpen (U : Set (WO S T)) → ∀ N : ℕ, FiniteDimensional ℂ (Submodule.span ℂ {f : WO S T → ℂ | IsThetaFunO ψ S T f ∧ (∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u f = f) ∧ ∀ l : List (D.what₂.Tau × Matrix (Fin T.rank) (Fin S.rank) ℂ), l.length = N → l.foldr (fun p f => annih (heisO ψ S T) θ p.1 (cplxO (sS p.1) (sT p.1)) p.2 f) f = 0}) := by
  intro D ψ θ S T sS sT hψ hθ _ _ U hU N
  let b := Module.finBasis ℝ (Fin T.rank → Fin S.rank → ℂ)
  let e : D.what₂.Tau × Fin (Module.finrank ℝ (Fin T.rank → Fin S.rank → ℂ)) →
    D.what₂.Tau × Matrix (Fin T.rank) (Fin S.rank) ℂ := fun i => (i.1, b i.2)
  choose A hA hA' using fun p : D.what₂.Tau × Matrix (Fin T.rank) (Fin S.rank) ℂ =>
    GlobalTheory.DatumFock.exists_annihLin hψ.1.1 hθ S T p.1 (cplxO (sS p.1) (sT p.1)) p.2
  obtain ⟨V, hV, h⟩ := exists_fg_of_words (levelSub ψ S T U) (fun i => A (e i))
    (fun i f => annih (heisO ψ S T) θ (e i).1 (cplxO (sS (e i).1) (sT (e i).1)) (e i).2 f)
    (fun i f hf => hA' _ f hf.1)
    (fun i f hf => ⟨GlobalTheory.FockIndep.annih_theta hψ hθ _ _ _ hf.1, fun u hu h0 => by
      rw [← hA' _ f hf.1, ← hA _ u h0, hf.2 u hu h0]⟩)
    (fg_vacua (sS := sS) (sT := sT) hψ hθ b hU _ inf_le_left fun f hf τ k =>
      (hA' (e (τ, k)) f hf.1.1).symm.trans (congrFun (LinearMap.mem_ker.1 hf.2) (τ, k))) N
  refine Module.Finite.iff_fg.2 (hV.of_le (Submodule.span_le.2 fun f hf => h f ⟨hf.1, hf.2.1⟩ fun l hl => ?_))
  have := hf.2.2 (l.map e) (by rw [List.length_map, hl])
  rwa [List.foldr_map] at this
end GlobalTheory.FockLevelDim
end
section
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.finiteDimensional_thetaFunctions_level_fockDegree : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : RealMat S) (sT : RealMat T), IsStdChar D ψ (-1) → IsInfFam θ → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → ∀ (U : AddSubgroup (WO S T)), IsOpen (U : Set (WO S T)) → ∀ N : ℕ, FiniteDimensional ℂ (Submodule.span ℂ {f : WO S T → ℂ | IsThetaFunO ψ S T f ∧ (∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u f = f) ∧ ∀ l : List (D.what₂.Tau × Matrix (Fin T.rank) (Fin S.rank) ℂ), l.length = N → l.foldr (fun p f => annih (heisO ψ S T) θ p.1 (cplxO (sS p.1) (sT p.1)) p.2 f) f = 0}) := by
  first | exact @GlobalTheory.FockLevelDim.finiteDimensional_level_degree | exact GlobalTheory.FockLevelDim.finiteDimensional_level_degree | (intros; apply GlobalTheory.FockLevelDim.finiteDimensional_level_degree <;> assumption)
end
section
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
namespace GlobalTheory.Core.Rk.IP
theorem isKFinVec_of_isFockVec : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : WRep S T) (sS : RealMat S) (sT : RealMat T), IsWeilDatumO ψ S T χS χT om → IsInfFam θ → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → ∀ K : Subgroup (GA D S), IsCompact (K : Set (GA D S)) → (∀ k ∈ K, ∀ τ, compAt θ τ (Formalism.L2.Theta.mt S k) * sS τ = sS τ * compAt θ τ (Formalism.L2.Theta.mt S k)) → ∀ f, IsFockVec ψ θ S T sS sT f → IsKFinVec om K f := by
  intro D ψ θ S T χS χT om sS sT hW hθ hS hT K hK hc f hf
  obtain ⟨hth, N, hN⟩ := hf
  obtain ⟨U, hU, hUK⟩ := GlobalTheory.T.exists_common_level_compact_translates_thetaFunction D ψ S T χS χT om hW (K : Set (GA D S)) hK f hth
  have hfd := GlobalTheory.T.finiteDimensional_thetaFunctions_level_fockDegree D ψ θ S T sS sT hW.std hθ hS hT U hU N
  refine @Submodule.finiteDimensional_of_le _ _ _ _ _ _ _ hfd (Submodule.span_mono ?_)
  rintro g ⟨k, hk, rfl⟩
  exact ⟨hW.om_pres _ f hth, hUK k hk,
    GlobalTheory.T.weilRep_preserves_fockDegree_of_commute_cartan D ψ θ S T χS χT om sS sT hW hθ k (hc k hk) N f hth hN⟩
end GlobalTheory.Core.Rk.IP
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : WRep S T) (sS : RealMat S) (sT : RealMat T), IsWeilDatumO ψ S T χS χT om → IsInfFam θ → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → ∀ K : Subgroup (GA D S), IsCompact (K : Set (GA D S)) → (∀ k ∈ K, ∀ τ, compAt θ τ (Formalism.L2.Theta.mt S k) * sS τ = sS τ * compAt θ τ (Formalism.L2.Theta.mt S k)) → ∀ f, IsFockVec ψ θ S T sS sT f → IsKFinVec om K f := by
  first | exact @GlobalTheory.Core.Rk.IP.isKFinVec_of_isFockVec | exact GlobalTheory.Core.Rk.IP.isKFinVec_of_isFockVec | (intros; apply GlobalTheory.Core.Rk.IP.isKFinVec_of_isFockVec <;> assumption)
