-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibPhi.coinv_cInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:46:25.063326+00:00
-- url     : https://prove2.me/submissions/0ce1b469-90b3-43f0-8078-da915927c6cd

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_08.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapIntertwinesRestrictionStatement
import Definitions.hex_19.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetKernelSpanTwistedCharacterStatement
import Definitions.hex_c3.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapInducedSurjectiveIntertwinerStatement
import Definitions.hex_b0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentLeParabolicStatement
import Definitions.hex_df.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjUnipotentCharacterCompatStatement
import Definitions.hex_5c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipotentLiftParabolicProjStatement
import Definitions.hex_5e.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemParabolicIffMemEmbeddedStatement
import Definitions.hex_b7.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjEmbeddingCompatStatement
import Definitions.hex_84.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDichotomyStatement
import Definitions.hex_d4.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedParabolicMulEmbeddedMirabolicStatement
import Definitions.hex_8d.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddedSmallNeighbourhoodFactorStatement
import Definitions.hex_a5.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousParabolicProjStatement
import Definitions.hex_72.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirabolicEmbeddingStatement
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentNormalStatement
import Definitions.hex_36.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistEquivStatement
import Definitions.hex_ce.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionCongrEquivStatement
import Definitions.hex_28.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeFunctorTwistEquivStatement
import Definitions.hex_d3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusParabolicProjFactorStatement
import Definitions.hex_d9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b1.hex_e0.Thm_GlobalTheory_T_jacquet_kernel_span_twisted_character
import Theorems.hex_bc.hex_ce.Thm_GlobalTheory_T_quotient_map_induced_surjective_intertwiner
import Theorems.hex_4e.hex_ba.Thm_GlobalTheory_T_quotient_map_intertwines_restriction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi
variable {G G' W W' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.CompanionTheory.LeibPhi
theorem _root_.solution (H U : Subgroup G) (hUH : U ≤ H) (hUn : U.Normal) (θ : U →* ℂˣ) (ι : G' →* G)
    (hι : Continuous ι) (hstab : ∀ (m : G') (n : U), ∃ h : ι m * (n : G) * (ι m)⁻¹ ∈ U, θ ⟨_, h⟩ = θ n)
    (H' : Subgroup G') (hH' : ∀ x, x ∈ H' ↔ ι x ∈ H)
    (σ : Representation ℂ H W) (hσ : IsSmooth σ) (σ' : Representation ℂ H' W') (q : W →ₗ[ℂ] W')
    (hqs : Function.Surjective q)
    (hq : ∀ (h : H') (hh : ι h ∈ H) (w : W), q (σ ⟨ι h, hh⟩ w) = σ' h (q w))
    (hker : ∀ w, q w = 0 ↔ w ∈ Submodule.span ℂ {y | ∃ (u : U) (v : W), y = σ ⟨u, hUH u.2⟩ v - (θ u : ℂ) • v})
    (hD : ∀ g : G, (∃ h ∈ H, ∃ x : G', g = h * ι x) ∨
      ∃ u : U, ∃ hx : g * (u : G) * g⁻¹ ∈ H, (∀ w, σ ⟨_, hx⟩ w = w) ∧ θ u ≠ 1)
    (hcl : IsClosed {g : G | ∃ h ∈ H, ∃ x : G', g = h * ι x})
    (hemb : ∀ K' ∈ 𝓝 (1 : G'), ∃ K ∈ 𝓝 (1 : G), ∀ x : G', ∀ h ∈ H, ∀ κ ∈ K, ι x = h * κ →
      ∃ h' ∈ H', ∃ κ' ∈ K', x = h' * κ')
    (hbase : ∀ O ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ O)
    (hcomp : ∃ K' ∈ 𝓝 (1 : G'), IsCompact K') :
    Nonempty ((twAct (cInd H σ) U θ ι hstab).Equiv (cInd H' σ')) := by
  classical
  have hex := GlobalTheory.T.quotient_map_intertwines_restriction H H' ι σ σ' q hι hH' hq hcl hemb hcomp
  choose T hT using hex
  have hext : ∀ F F' : cIndSpace H' σ', (∀ x, F.1.1.1 x = F'.1.1.1 x) → F = F' := fun F F' h =>
    Subtype.ext (Subtype.ext (Subtype.ext (funext h)))
  let Tl : cIndSpace H σ →ₗ[ℂ] cIndSpace H' σ' :=
    { toFun := T
      map_add' := fun a b => hext _ _ fun x => by
        rw [hT]
        show _ = (T a).1.1.1 x + (T b).1.1.1 x
        rw [hT, hT, ← map_add]
        rfl
      map_smul' := fun c a => hext _ _ fun x => by
        rw [hT]
        show _ = c • (T a).1.1.1 x
        rw [hT, ← map_smul]
        rfl }
  have hTl : ∀ f x, (Tl f).1.1.1 x = q (f.1.1.1 (ι x)) := hT
  have hkill : twKer (cInd H σ) U θ ≤ LinearMap.ker Tl := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, e, rfl⟩
    show Tl _ = 0
    refine hext _ _ fun x => ?_
    rw [hTl]
    obtain ⟨hv, hθ⟩ := hstab x u
    have hvH : ι x * (u : G) * (ι x)⁻¹ ∈ H := hUH hv
    have e1 : (cInd H σ (u : G) e - (θ u : ℂ) • e).1.1.1 (ι x) =
        σ ⟨_, hvH⟩ (e.1.1.1 (ι x)) - (θ ⟨_, hv⟩ : ℂ) • e.1.1.1 (ι x) := by
      rw [hθ]
      show e.1.1.1 (ι x * (u : G)) - (θ u : ℂ) • e.1.1.1 (ι x) = _
      have e2 := e.1.1.2 ⟨_, hvH⟩ (ι x)
      have e3 : e.1.1.1 (ι x * (u : G)) = e.1.1.1 (ι x * (u : G) * (ι x)⁻¹ * ι x) := by
        congr 1; group
      rw [e3]
      exact congrArg (· - _) e2
    rw [e1]
    show _ = (0 : W')
    exact (hker _).2 (Submodule.subset_span ⟨⟨_, hv⟩, _, rfl⟩)
  let Tq := (twKer (cInd H σ) U θ).liftQ Tl hkill
  have hinj : Function.Injective Tq := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h0 : Tl f = 0 := hy
    refine (Submodule.Quotient.mk_eq_zero _).2 (GlobalTheory.T.jacquet_kernel_span_twisted_character H U hUH hUn θ ι hstab σ q hσ hker hD hbase f fun x => ?_)
    rw [← hTl, h0]
    rfl
  have hsurj : Function.Surjective Tq := by
    intro F
    obtain ⟨f, hf⟩ := GlobalTheory.T.quotient_map_induced_surjective_intertwiner H H' ι σ σ' q hι hσ hqs hH' hq hemb hbase F
    refine ⟨Submodule.Quotient.mk f, ?_⟩
    show Tl f = F
    exact hext _ _ fun x => by rw [hTl, hf]
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofBijective Tq ⟨hinj, hsurj⟩) fun y => ?_⟩
  refine LinearMap.ext fun z => ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine hext _ _ fun x => ?_
  have e1 : (twAct (cInd H σ) U θ ι hstab y) (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (cInd H σ (ι y) f) := rfl
  show (Tq (twAct (cInd H σ) U θ ι hstab y (Submodule.Quotient.mk f))).1.1.1 x =
    (Tq (Submodule.Quotient.mk f)).1.1.1 (x * y)
  rw [e1]
  show (Tl _).1.1.1 x = (Tl f).1.1.1 (x * y)
  rw [hTl, hTl, map_mul]
  rfl
end GlobalTheory.CompanionTheory.LeibPhi
