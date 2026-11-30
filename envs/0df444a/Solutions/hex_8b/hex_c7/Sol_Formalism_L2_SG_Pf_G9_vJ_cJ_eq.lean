-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G9.vJ_cJ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:15:24.093087+00:00
-- url     : https://prove2.me/submissions/711ba460-5d61-4cea-b591-d35626cb74e7

import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanExists
import Definitions.hex_dd.hex_f7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsRepsOfCover
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_cb.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NondegenerateOnOrthCompl
import Theorems.hex_ea.hex_0f.Thm_Formalism_L2_SG_Pf_G9_vJof_eq_of_jordan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G9
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.SG.Pf.G9
theorem _root_.solution (h2 : JordanInv) (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F)
    {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) {X : Submodule K V} {L : Submodule (𝓞 K) V}
    (hL : IsLatIn X L) {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) {b a}
    (hJ : IsJordanIn h X L 𝔭 b a) : vJ h X L 𝔭 = vJof 𝔭 a ∧ cJ h X L 𝔭 = cJof 𝔭 a := by
  have key : ∀ b' a', IsJordanIn h X L 𝔭 b' a' → vJof 𝔭 a' = vJof 𝔭 a ∧ cJof 𝔭 a' = cJof 𝔭 a :=
    fun b' a' hJ' => vJof_eq_of_jordan h2 hK hF hs hL hL h𝔭 hJ' hJ ⟨LinearEquiv.refl _ _⟩
  constructor
  · have e : {v | ∃ b a, IsJordanIn h X L 𝔭 b a ∧ v = vJof 𝔭 a} = {vJof 𝔭 a} := by
      ext v
      constructor
      · rintro ⟨b', a', hJ', rfl⟩
        exact (key b' a' hJ').1
      · rintro rfl
        exact ⟨b, a, hJ, rfl⟩
    unfold vJ
    rw [e, csInf_singleton]
  · have e : {v | ∃ b a, IsJordanIn h X L 𝔭 b a ∧ v = cJof 𝔭 a} = {cJof 𝔭 a} := by
      ext v
      constructor
      · rintro ⟨b', a', hJ', rfl⟩
        exact (key b' a' hJ').2
      · rintro rfl
        exact ⟨b, a, hJ, rfl⟩
    unfold cJ
    rw [e, csInf_singleton]
end Formalism.L2.SG.Pf.G9
