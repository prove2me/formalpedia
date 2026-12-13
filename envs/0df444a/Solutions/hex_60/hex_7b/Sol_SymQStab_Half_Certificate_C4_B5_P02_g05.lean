-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P02_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:51:34.842578+00:00
-- url     : https://prove2.me/submissions/abf7a118-b54c-4115-bc37-e5f0060b5270

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B5_sub_65_p0 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14836940 18622434) (.lf 17186681 21643530)) (.spT (.lf 14755423 18591906) (.lf 17169946 21610061))) (.lf 26732904 33622329)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p1 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14726632 18548985) (.lf 17136444 21561251)) (.spT (.lf 14712278 18510166) (.lf 17119742 21519495))) (.lf 26680742 33525028)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p2 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14690727 18477141) (.lf 17094664 21482062)) (.spT (.lf 14662090 18433014) (.lf 17061341 21432078))) (.lf 26615692 33425001)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p3 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14647772 18401087) (.lf 17044680 21397222)) (.spT (.lf 14626325 18363881) (.lf 17019724 21355629))) (.lf 26576723 33416175)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p4 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14604927 18333453) (.lf 16994825 21320825)) (.spT (.lf 14590665 18294879) (.lf 16978228 21279333))) (.lf 26511926 33242097)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p5 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14569302 18264895) (.lf 16953370 21244979)) (.spT (.lf 14540819 18221004) (.lf 16920225 21195262))) (.lf 26473110 33243921)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p6 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14526678 18195147) (.lf 16903770 21166513)) (.spT (.lf 14505367 18158176) (.lf 16878973 21125183))) (.lf 26408566 33144466)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p7 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14491229 18123523) (.lf 16862521 21087638)) (.spT (.lf 14469960 18094874) (.lf 16837772 21054639))) (.lf 26357012 33058708)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p8 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14383142 17996083) (.lf 16813171 21017200)) (.spT (.lf 14369055 17966108) (.lf 16796704 20984265))) (.lf 26305614 32973160)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p9 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14353250 17929698) (.lf 16778228 20944536)) (.spT (.lf 14325271 17894692) (.lf 16745522 20903653))) (.lf 26338435 32877249)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p10 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14311275 17859646) (.lf 16729161 20865667)) (.spT (.lf 14290321 17823225) (.lf 16704668 20824845))) (.lf 26299859 32805397)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p11 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14269408 17796153) (.lf 16680222 20793381)) (.spT (.lf 14248496 17759803) (.lf 16655776 20752638))) (.lf 26248542 32709814)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p12 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14234608 17735996) (.lf 16639542 20725913)) (.spT (.lf 14220693 17698255) (.lf 16623276 20685250))) (.lf 26197325 32635360)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p13 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14141962 17672192) (.lf 16607074 20656275)) (.spT (.lf 14179058 17645558) (.lf 16574607 20623808))) (.lf 26229742 32634135)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p14 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14105263 17613067) (.lf 16563978 20589407)) (.spT (.lf 14091528 17583708) (.lf 16547850 20557150))) (.lf 26191395 32552361)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_65_p15 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14070897 17550407) (.lf 16523622 20519496)) (.spT (.lf 14050325 17522538) (.lf 16499464 20487286))) (.lf 26153047 32481040)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_65 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14836940 18622434) (.lf 17186681 21643530)) (.spT (.lf 14755423 18591906) (.lf 17169946 21610061))) (.lf 26732904 33622329)) (.spT (.spC (.spT (.lf 14726632 18548985) (.lf 17136444 21561251)) (.spT (.lf 14712278 18510166) (.lf 17119742 21519495))) (.lf 26680742 33525028))) (.spC (.spT (.spC (.spT (.lf 14690727 18477141) (.lf 17094664 21482062)) (.spT (.lf 14662090 18433014) (.lf 17061341 21432078))) (.lf 26615692 33425001)) (.spT (.spC (.spT (.lf 14647772 18401087) (.lf 17044680 21397222)) (.spT (.lf 14626325 18363881) (.lf 17019724 21355629))) (.lf 26576723 33416175)))) (.spC (.spC (.spT (.spC (.spT (.lf 14604927 18333453) (.lf 16994825 21320825)) (.spT (.lf 14590665 18294879) (.lf 16978228 21279333))) (.lf 26511926 33242097)) (.spT (.spC (.spT (.lf 14569302 18264895) (.lf 16953370 21244979)) (.spT (.lf 14540819 18221004) (.lf 16920225 21195262))) (.lf 26473110 33243921))) (.spC (.spT (.spC (.spT (.lf 14526678 18195147) (.lf 16903770 21166513)) (.spT (.lf 14505367 18158176) (.lf 16878973 21125183))) (.lf 26408566 33144466)) (.spT (.spC (.spT (.lf 14491229 18123523) (.lf 16862521 21087638)) (.spT (.lf 14469960 18094874) (.lf 16837772 21054639))) (.lf 26357012 33058708))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14383142 17996083) (.lf 16813171 21017200)) (.spT (.lf 14369055 17966108) (.lf 16796704 20984265))) (.lf 26305614 32973160)) (.spT (.spC (.spT (.lf 14353250 17929698) (.lf 16778228 20944536)) (.spT (.lf 14325271 17894692) (.lf 16745522 20903653))) (.lf 26338435 32877249))) (.spC (.spT (.spC (.spT (.lf 14311275 17859646) (.lf 16729161 20865667)) (.spT (.lf 14290321 17823225) (.lf 16704668 20824845))) (.lf 26299859 32805397)) (.spT (.spC (.spT (.lf 14269408 17796153) (.lf 16680222 20793381)) (.spT (.lf 14248496 17759803) (.lf 16655776 20752638))) (.lf 26248542 32709814)))) (.spC (.spC (.spT (.spC (.spT (.lf 14234608 17735996) (.lf 16639542 20725913)) (.spT (.lf 14220693 17698255) (.lf 16623276 20685250))) (.lf 26197325 32635360)) (.spT (.spC (.spT (.lf 14141962 17672192) (.lf 16607074 20656275)) (.spT (.lf 14179058 17645558) (.lf 16574607 20623808))) (.lf 26229742 32634135))) (.spC (.spT (.spC (.spT (.lf 14105263 17613067) (.lf 16563978 20589407)) (.spT (.lf 14091528 17583708) (.lf 16547850 20557150))) (.lf 26191395 32552361)) (.spT (.spC (.spT (.lf 14070897 17550407) (.lf 16523622 20519496)) (.spT (.lf 14050325 17522538) (.lf 16499464 20487286))) (.lf 26153047 32481040)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B5_sub_65_p0 c4_B5_sub_65_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B5_sub_65_p2 c4_B5_sub_65_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B5_sub_65_p4 c4_B5_sub_65_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B5_sub_65_p6 c4_B5_sub_65_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B5_sub_65_p8 c4_B5_sub_65_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B5_sub_65_p10 c4_B5_sub_65_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B5_sub_65_p12 c4_B5_sub_65_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B5_sub_65_p14 c4_B5_sub_65_p15))))

private theorem c4_B5_sub_66_p0 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14097917 17495273) (.lf 16479757 20456480)) (.spT (.lf 14019852 17457968) (.lf 16463679 20416285))) (.lf 26109067 32397909)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p1 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13999328 17427741) (.lf 16439578 20381727)) (.spT (.lf 13992496 17340927) (.lf 16431555 20357658))) (.lf 26058122 32323926)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p2 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13972039 17307980) (.lf 16407532 20320300)) (.spT (.lf 13958394 17278875) (.lf 16391509 20288254))) (.lf 26020025 32253050)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p3 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13937957 17253944) (.lf 16367510 20258916)) (.spT (.lf 13924333 17216882) (.lf 16351510 20218917))) (.lf 25981929 32182195)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p4 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13910761 17201424) (.lf 16335573 20200533)) (.spT (.lf 13883565 17159383) (.lf 16303636 20152628))) (.lf 25931232 32108532)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p5 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13870020 17143834) (.lf 16287730 20134160)) (.spT (.lf 13856436 17114858) (.lf 16271778 20102254))) (.lf 25905933 32030541)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p6 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13842930 17077900) (.lf 16255918 20062385)) (.spT (.lf 13829372 17048980) (.lf 16239997 20030542))) (.lf 25855336 31967374)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p7 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13809134 17021954) (.lf 16216231 19999153)) (.spT (.lf 13795596 17008975) (.lf 16200333 19983254))) (.lf 25817499 31886719)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p8 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13788947 16983552) (.lf 16192525 19956398)) (.spT (.lf 13775428 16954717) (.lf 16176650 19924648))) (.lf 25779757 31826587)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p9 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13700180 16914026) (.lf 16162424 19881346)) (.spT (.lf 13736589 16896251) (.lf 16131040 19857809))) (.lf 25905992 31920383)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p10 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13723201 16867125) (.lf 16115318 19825797)) (.spT (.lf 13646962 16775761) (.lf 16099642 19794444))) (.lf 25880743 31853099)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p11 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13640260 16766190) (.lf 16091735 19783390)) (.spT (.lf 13613722 16725099) (.lf 16060428 19736430))) (.lf 25842869 31793091)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p12 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13606987 16705309) (.lf 16052483 19715149)) (.spT (.lf 13593738 16676979) (.lf 16036852 19683888))) (.lf 25804933 31722852)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p13 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13573835 16654754) (.lf 16013372 19657262)) (.spT (.lf 13560605 16626466) (.lf 15997764 19626046))) (.lf 25767151 31662991)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p14 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13553990 16606798) (.lf 15989961 19604915)) (.spT (.lf 13534174 16580011) (.lf 15966584 19573746))) (.lf 25729480 31593092)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_66_p15 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13527563 16552030) (.lf 15958784 19544302)) (.spT (.lf 13514365 16531595) (.lf 15943214 19520948))) (.lf 25704365 31536347)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_66 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14097917 17495273) (.lf 16479757 20456480)) (.spT (.lf 14019852 17457968) (.lf 16463679 20416285))) (.lf 26109067 32397909)) (.spT (.spC (.spT (.lf 13999328 17427741) (.lf 16439578 20381727)) (.spT (.lf 13992496 17340927) (.lf 16431555 20357658))) (.lf 26058122 32323926))) (.spC (.spT (.spC (.spT (.lf 13972039 17307980) (.lf 16407532 20320300)) (.spT (.lf 13958394 17278875) (.lf 16391509 20288254))) (.lf 26020025 32253050)) (.spT (.spC (.spT (.lf 13937957 17253944) (.lf 16367510 20258916)) (.spT (.lf 13924333 17216882) (.lf 16351510 20218917))) (.lf 25981929 32182195)))) (.spC (.spC (.spT (.spC (.spT (.lf 13910761 17201424) (.lf 16335573 20200533)) (.spT (.lf 13883565 17159383) (.lf 16303636 20152628))) (.lf 25931232 32108532)) (.spT (.spC (.spT (.lf 13870020 17143834) (.lf 16287730 20134160)) (.spT (.lf 13856436 17114858) (.lf 16271778 20102254))) (.lf 25905933 32030541))) (.spC (.spT (.spC (.spT (.lf 13842930 17077900) (.lf 16255918 20062385)) (.spT (.lf 13829372 17048980) (.lf 16239997 20030542))) (.lf 25855336 31967374)) (.spT (.spC (.spT (.lf 13809134 17021954) (.lf 16216231 19999153)) (.spT (.lf 13795596 17008975) (.lf 16200333 19983254))) (.lf 25817499 31886719))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13788947 16983552) (.lf 16192525 19956398)) (.spT (.lf 13775428 16954717) (.lf 16176650 19924648))) (.lf 25779757 31826587)) (.spT (.spC (.spT (.lf 13700180 16914026) (.lf 16162424 19881346)) (.spT (.lf 13736589 16896251) (.lf 16131040 19857809))) (.lf 25905992 31920383))) (.spC (.spT (.spC (.spT (.lf 13723201 16867125) (.lf 16115318 19825797)) (.spT (.lf 13646962 16775761) (.lf 16099642 19794444))) (.lf 25880743 31853099)) (.spT (.spC (.spT (.lf 13640260 16766190) (.lf 16091735 19783390)) (.spT (.lf 13613722 16725099) (.lf 16060428 19736430))) (.lf 25842869 31793091)))) (.spC (.spC (.spT (.spC (.spT (.lf 13606987 16705309) (.lf 16052483 19715149)) (.spT (.lf 13593738 16676979) (.lf 16036852 19683888))) (.lf 25804933 31722852)) (.spT (.spC (.spT (.lf 13573835 16654754) (.lf 16013372 19657262)) (.spT (.lf 13560605 16626466) (.lf 15997764 19626046))) (.lf 25767151 31662991))) (.spC (.spT (.spC (.spT (.lf 13553990 16606798) (.lf 15989961 19604915)) (.spT (.lf 13534174 16580011) (.lf 15966584 19573746))) (.lf 25729480 31593092)) (.spT (.spC (.spT (.lf 13527563 16552030) (.lf 15958784 19544302)) (.spT (.lf 13514365 16531595) (.lf 15943214 19520948))) (.lf 25704365 31536347)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B5_sub_66_p0 c4_B5_sub_66_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B5_sub_66_p2 c4_B5_sub_66_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B5_sub_66_p4 c4_B5_sub_66_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B5_sub_66_p6 c4_B5_sub_66_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B5_sub_66_p8 c4_B5_sub_66_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B5_sub_66_p10 c4_B5_sub_66_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B5_sub_66_p12 c4_B5_sub_66_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B5_sub_66_p14 c4_B5_sub_66_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14836940 18622434) (.lf 17186681 21643530)) (.spT (.lf 14755423 18591906) (.lf 17169946 21610061))) (.lf 26732904 33622329)) (.spT (.spC (.spT (.lf 14726632 18548985) (.lf 17136444 21561251)) (.spT (.lf 14712278 18510166) (.lf 17119742 21519495))) (.lf 26680742 33525028))) (.spC (.spT (.spC (.spT (.lf 14690727 18477141) (.lf 17094664 21482062)) (.spT (.lf 14662090 18433014) (.lf 17061341 21432078))) (.lf 26615692 33425001)) (.spT (.spC (.spT (.lf 14647772 18401087) (.lf 17044680 21397222)) (.spT (.lf 14626325 18363881) (.lf 17019724 21355629))) (.lf 26576723 33416175)))) (.spC (.spC (.spT (.spC (.spT (.lf 14604927 18333453) (.lf 16994825 21320825)) (.spT (.lf 14590665 18294879) (.lf 16978228 21279333))) (.lf 26511926 33242097)) (.spT (.spC (.spT (.lf 14569302 18264895) (.lf 16953370 21244979)) (.spT (.lf 14540819 18221004) (.lf 16920225 21195262))) (.lf 26473110 33243921))) (.spC (.spT (.spC (.spT (.lf 14526678 18195147) (.lf 16903770 21166513)) (.spT (.lf 14505367 18158176) (.lf 16878973 21125183))) (.lf 26408566 33144466)) (.spT (.spC (.spT (.lf 14491229 18123523) (.lf 16862521 21087638)) (.spT (.lf 14469960 18094874) (.lf 16837772 21054639))) (.lf 26357012 33058708))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14383142 17996083) (.lf 16813171 21017200)) (.spT (.lf 14369055 17966108) (.lf 16796704 20984265))) (.lf 26305614 32973160)) (.spT (.spC (.spT (.lf 14353250 17929698) (.lf 16778228 20944536)) (.spT (.lf 14325271 17894692) (.lf 16745522 20903653))) (.lf 26338435 32877249))) (.spC (.spT (.spC (.spT (.lf 14311275 17859646) (.lf 16729161 20865667)) (.spT (.lf 14290321 17823225) (.lf 16704668 20824845))) (.lf 26299859 32805397)) (.spT (.spC (.spT (.lf 14269408 17796153) (.lf 16680222 20793381)) (.spT (.lf 14248496 17759803) (.lf 16655776 20752638))) (.lf 26248542 32709814)))) (.spC (.spC (.spT (.spC (.spT (.lf 14234608 17735996) (.lf 16639542 20725913)) (.spT (.lf 14220693 17698255) (.lf 16623276 20685250))) (.lf 26197325 32635360)) (.spT (.spC (.spT (.lf 14141962 17672192) (.lf 16607074 20656275)) (.spT (.lf 14179058 17645558) (.lf 16574607 20623808))) (.lf 26229742 32634135))) (.spC (.spT (.spC (.spT (.lf 14105263 17613067) (.lf 16563978 20589407)) (.spT (.lf 14091528 17583708) (.lf 16547850 20557150))) (.lf 26191395 32552361)) (.spT (.spC (.spT (.lf 14070897 17550407) (.lf 16523622 20519496)) (.spT (.lf 14050325 17522538) (.lf 16499464 20487286))) (.lf 26153047 32481040)))))) = true) ∧
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14097917 17495273) (.lf 16479757 20456480)) (.spT (.lf 14019852 17457968) (.lf 16463679 20416285))) (.lf 26109067 32397909)) (.spT (.spC (.spT (.lf 13999328 17427741) (.lf 16439578 20381727)) (.spT (.lf 13992496 17340927) (.lf 16431555 20357658))) (.lf 26058122 32323926))) (.spC (.spT (.spC (.spT (.lf 13972039 17307980) (.lf 16407532 20320300)) (.spT (.lf 13958394 17278875) (.lf 16391509 20288254))) (.lf 26020025 32253050)) (.spT (.spC (.spT (.lf 13937957 17253944) (.lf 16367510 20258916)) (.spT (.lf 13924333 17216882) (.lf 16351510 20218917))) (.lf 25981929 32182195)))) (.spC (.spC (.spT (.spC (.spT (.lf 13910761 17201424) (.lf 16335573 20200533)) (.spT (.lf 13883565 17159383) (.lf 16303636 20152628))) (.lf 25931232 32108532)) (.spT (.spC (.spT (.lf 13870020 17143834) (.lf 16287730 20134160)) (.spT (.lf 13856436 17114858) (.lf 16271778 20102254))) (.lf 25905933 32030541))) (.spC (.spT (.spC (.spT (.lf 13842930 17077900) (.lf 16255918 20062385)) (.spT (.lf 13829372 17048980) (.lf 16239997 20030542))) (.lf 25855336 31967374)) (.spT (.spC (.spT (.lf 13809134 17021954) (.lf 16216231 19999153)) (.spT (.lf 13795596 17008975) (.lf 16200333 19983254))) (.lf 25817499 31886719))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13788947 16983552) (.lf 16192525 19956398)) (.spT (.lf 13775428 16954717) (.lf 16176650 19924648))) (.lf 25779757 31826587)) (.spT (.spC (.spT (.lf 13700180 16914026) (.lf 16162424 19881346)) (.spT (.lf 13736589 16896251) (.lf 16131040 19857809))) (.lf 25905992 31920383))) (.spC (.spT (.spC (.spT (.lf 13723201 16867125) (.lf 16115318 19825797)) (.spT (.lf 13646962 16775761) (.lf 16099642 19794444))) (.lf 25880743 31853099)) (.spT (.spC (.spT (.lf 13640260 16766190) (.lf 16091735 19783390)) (.spT (.lf 13613722 16725099) (.lf 16060428 19736430))) (.lf 25842869 31793091)))) (.spC (.spC (.spT (.spC (.spT (.lf 13606987 16705309) (.lf 16052483 19715149)) (.spT (.lf 13593738 16676979) (.lf 16036852 19683888))) (.lf 25804933 31722852)) (.spT (.spC (.spT (.lf 13573835 16654754) (.lf 16013372 19657262)) (.spT (.lf 13560605 16626466) (.lf 15997764 19626046))) (.lf 25767151 31662991))) (.spC (.spT (.spC (.spT (.lf 13553990 16606798) (.lf 15989961 19604915)) (.spT (.lf 13534174 16580011) (.lf 15966584 19573746))) (.lf 25729480 31593092)) (.spT (.spC (.spT (.lf 13527563 16552030) (.lf 15958784 19544302)) (.spT (.lf 13514365 16531595) (.lf 15943214 19520948))) (.lf 25704365 31536347)))))) = true) :=
  ⟨c4_B5_sub_65, c4_B5_sub_66⟩
