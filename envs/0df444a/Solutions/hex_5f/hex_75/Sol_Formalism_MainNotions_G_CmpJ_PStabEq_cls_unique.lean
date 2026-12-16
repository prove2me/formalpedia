-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PStabEq.cls_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:42:21.003577+00:00
-- url     : https://prove2.me/submissions/e1d6be45-4034-4267-9b9c-eb95218a9cd8

import Definitions.hex_f6.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_KerLabelsMu
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Theorems.hex_70.hex_58.Thm_Formalism_L2_G_ptOne_of
import Theorems.hex_4c.hex_e6.Thm_Formalism_UG_P_bc_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PStabEq
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p}
variable {A : LocAt F E n G} (S : StepLevel F E σ J T f bad)
variable {S}
variable (H : LocGood σ J A) (hW : LocInt A) (hH : LocHyp S A) (hHc : LocHypC S A) (hbad : ∀ w ∈ bad, ((p : ℕ) : 𝓞 F) ∉ w.asIdeal)
  (hA : A.ActB)
  (hΓ : ∀ i (γ : (G.lev i).Γ), (A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i ∈
        UPts σ J (FiniteAdeleRing (𝓞 F) F) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal → bc (prV (E := E) w)
        ((A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i) ∈ S.Uloc w)
  (hU : ∀ i (γ : (G.lev i).Γ), A.gamI i γ ∈ UJ (σ : E →+* E) J)
set_option maxHeartbeats 2000000
include H hW hH hbad
namespace Formalism.MainNotions.G.CmpJ.PStabEq
theorem _root_.solution {cl : Type} (y : cl → UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (hy : Function.Injective (fun c => (Quotient.mk'' (y c) : Cls S))) (i : G.comp) (L : G.P.Tup)
    (g g' : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (hL : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)))
    (hL' : ∀ v, L v = colSpan (G.P.W v) (g' v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)))
    (c c' : cl) (γ₁ γ₂ : GL (Fin n) E) (hγ₁ : γ₁ ∈ UJ (σ : E →+* E) J) (hγ₂ : γ₂ ∈ UJ (σ : E →+* E) J) (κ₁ κ₂ : S.U)
    (h1 : A.IsPt i g (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₁ * (y c).1 * κ₁.1))
    (h2 : A.IsPt i g' (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₂ * (y c').1 * κ₂.1)) : c = c' := by
  obtain ⟨κ, e, -⟩ := ptOne_of S hW hH hbad i L g g'
    ⟨_, Subgroup.mul_mem _ (Subgroup.mul_mem _ (bc_mem hγ₁) (y c).2) (U_le κ₁.2)⟩
    ⟨_, Subgroup.mul_mem _ (Subgroup.mul_mem _ (bc_mem hγ₂) (y c').2) (U_le κ₂.2)⟩ hL hL' h1 h2
  have e' : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₂ * (y c').1 * κ₂.1 =
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₁ * (y c).1 * κ₁.1 * κ.1 := e
  have hγ : γ₂⁻¹ * γ₁ ∈ UJ (σ : E →+* E) J := Subgroup.mul_mem _ (Subgroup.inv_mem _ hγ₂) hγ₁
  have hκ : κ₁.1 * κ.1 * κ₂.1⁻¹ ∈ S.U := S.U.mul_mem (S.U.mul_mem κ₁.2 κ.2) (S.U.inv_mem κ₂.2)
  apply hy
  show (Quotient.mk'' (y c) : Cls S) = Quotient.mk'' (y c')
  refine (DoubleCoset.eq _ _ _ _).2 ⟨⟨_, bc_mem hγ⟩, Subgroup.mem_subgroupOf.2 ⟨γ₂⁻¹ * γ₁, hγ, rfl⟩, ⟨_, U_le hκ⟩,
    Subgroup.mem_subgroupOf.2 hκ, Subtype.ext ?_⟩
  show (y c').1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (γ₂⁻¹ * γ₁) * (y c).1 * (κ₁.1 * κ.1 * κ₂.1⁻¹)
  have : (y c').1 = (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₂)⁻¹ *
      (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₂ * (y c').1 * κ₂.1) * κ₂.1⁻¹ := by group
  rw [this, e', map_mul, map_inv]
  group
end Formalism.MainNotions.G.CmpJ.PStabEq
