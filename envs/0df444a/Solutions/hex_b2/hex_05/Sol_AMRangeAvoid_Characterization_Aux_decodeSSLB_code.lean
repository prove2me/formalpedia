-- Prove2me | solution 1 for AMRangeAvoid.Characterization.Aux.decodeSSLB_code
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:15:41.115287+00:00
-- url     : https://prove2.me/submissions/6a26fd48-295b-4d9d-b47c-af2f11cfe20b

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization

theorem bitsNat_bits (n : ℕ) : bitsNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsNat]
  | bit b m h ih =>
    rw [Nat.bits_append_bit _ _ h, bitsNat, ih]
    cases b <;> simp [Nat.bit] <;> omega

theorem readUnary_rep (n : ℕ) (rest : Bits) :
    readUnary (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readUnary, ih]

theorem readFrame_frame (b rest : Bits) : readFrame (frame b ++ rest) = some (b, rest) := by
  unfold readFrame frame
  rw [List.append_assoc, List.append_assoc, List.singleton_append, readUnary_rep]
  simp

theorem readNat_natCode (n : ℕ) (rest : Bits) : readNat (natCode n ++ rest) = some (n, rest) := by
  unfold readNat natCode
  rw [readFrame_frame]
  simp [bitsNat_bits]

theorem readGate_code (g : Gate) (rest : Bits) : readGate (g.code ++ rest) = some (g, rest) := by
  cases g with
  | const b =>
    simp only [Gate.code, List.append_assoc, List.singleton_append, readGate, readNat_natCode]
    rfl
  | input i => simp [Gate.code, readGate, List.append_assoc, readNat_natCode]
  | neg i => simp [Gate.code, readGate, List.append_assoc, readNat_natCode]
  | conj i j => simp [Gate.code, readGate, List.append_assoc, readNat_natCode]
  | disj i j => simp [Gate.code, readGate, List.append_assoc, readNat_natCode]

theorem readGates_code (gs : List Gate) (rest : Bits) :
    readGates gs.length ((gs.map Gate.code).flatten ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [readGates, List.append_assoc, readGate_code, ih]

theorem readNats_code (os : List ℕ) (rest : Bits) :
    readNats os.length ((os.map natCode).flatten ++ rest) = some (os, rest) := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [readNats, List.append_assoc, readNat_natCode, ih]

theorem readCircuit_code (C : Circuit) (hC : C.valid = true) (rest : Bits) :
    readCircuit (C.code ++ rest) = some (C, rest) := by
  obtain ⟨inp, gs, os⟩ := C
  unfold readCircuit Circuit.code
  simp only [List.append_assoc]
  rw [readFrame_frame]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have h1 : (List.replicate inp false).any id = false := by simp
  simp only [h1, Bool.false_eq_true, ↓reduceIte, readNat_natCode, Option.bind_some,
    readGates_code, readNats_code, List.length_replicate]
  simp [hC]

end AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization

theorem solution (I : SSLBInstance) (h : I.valid = true) :
    decodeSSLB I.code = some I := by
  obtain ⟨n, w, τ, P, C⟩ := I
  have hv := h
  simp only [SSLBInstance.valid, Bool.and_eq_true] at hv
  obtain ⟨⟨_, hP⟩, hCv⟩ := hv
  unfold decodeSSLB SSLBInstance.code
  simp only [List.append_assoc]
  rw [Aux.CODEC.readNat_natCode]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Aux.CODEC.readNat_natCode]; simp only [Option.bind_some]
  rw [Aux.CODEC.readNat_natCode]; simp only [Option.bind_some]
  rw [Aux.CODEC.readCircuit_code _ hP]; simp only [Option.bind_some]
  rw [← List.append_nil C.code, Aux.CODEC.readCircuit_code _ hCv]
  simp [h]
