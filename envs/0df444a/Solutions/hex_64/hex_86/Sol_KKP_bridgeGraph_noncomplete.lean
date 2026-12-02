-- Prove2me | solution 1 for KKP.bridgeGraph_noncomplete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:59:26.192361+00:00
-- url     : https://prove2.me/submissions/7d4af428-6753-46be-8e00-1c3b381ba753

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 3 ≤ s) : bridgeGraph s ≠ ⊤ := by
  intro h
  let u : BridgeVertex s := .inl (0, ⟨0, by omega⟩)
  let v : BridgeVertex s := .inl (0, ⟨1, by omega⟩)
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  have ha : (bridgeGraph s).Adj u v := by rw [h]; exact huv
  simp [u, v, bridgeGraph, bridgeAdj] at ha
end KKP
