-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.UnimodularLocalization.vd_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:28:52.356328+00:00
-- url     : https://prove2.me/submissions/dc0b1538-bd51-4765-a2ab-9f7b88342452

import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_0f.hex_77.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AlgebraMapIntCastSmul
import Definitions.hex_73.hex_48.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LamGEqOneOfOrtho
import Definitions.hex_fc.hex_63.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NkCountLocF
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_b2.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeOfFibLocNeZeroGood
import Theorems.hex_4d.hex_6e.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_gmap
import Theorems.hex_0b.hex_30.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_apply_mem_gmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.HermitianLattices.Ext.L3.SplitA
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
theorem _root_.solution {g : V ≃ₗ[K] V} (hg : g ∈ Formalism.HermitianLatticesTheory.isom h) (L : Submodule (𝓞 K) V)
    (𝔭 : Ideal (𝓞 F)) : vd h (Formalism.HermitianLatticesTheory.gmap g L) 𝔭 = vd h L 𝔭 := by
  have e : discrIdeal h (Formalism.HermitianLatticesTheory.gmap g L) = discrIdeal h L := by
    unfold discrIdeal
    congr 1
    ext z
    constructor
    · rintro ⟨x, hx, e⟩
      refine ⟨fun i => g.symm (x i), fun i => (Formalism.HermitianLatticesTheory.isomAct_mem_gmap g L _).mp (hx i), ?_⟩
      rw [e]
      congr 1
      ext i j
      exact (SplitBAux.isom_apply (SplitBAux.symm_mem_isom hg) _ _).symm
    · rintro ⟨x, hx, e⟩
      refine ⟨fun i => g (x i), fun i => StabilizerLattices.apply_mem_gmap g (hx i), ?_⟩
      rw [e]
      congr 1
      ext i j
      exact (SplitBAux.isom_apply hg _ _).symm
  unfold vd
  rw [e]
end Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
