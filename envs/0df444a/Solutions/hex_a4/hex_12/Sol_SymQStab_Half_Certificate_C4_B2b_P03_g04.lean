-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:50.536433+00:00
-- url     : https://prove2.me/submissions/e00d2b4f-a8d8-4c01-8369-998d23443a45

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_73_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37533403 37533403) (.lf 39314525 45591094)) (.spT (.lf 37413690 37413690) (.lf 39237814 45437672))) (.spC (.spT (.lf 37297031 37297031) (.lf 39122934 45284585)) (.spT (.lf 37183336 37183336) (.lf 39046597 45170079)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_73_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37072521 37072521) (.lf 38932570 45018254)) (.spT (.lf 36964502 36964502) (.lf 38837613 44885314))) (.spC (.spT (.lf 36859200 36859200) (.lf 38743025 44752780)) (.spT (.lf 36756539 36756539) (.lf 38667429 44639386)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_73_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36656446 36656446) (.lf 38555123 44489384)) (.spT (.lf 36558851 36558851) (.lf 38498701 44376540))) (.spC (.spT (.lf 36463684 36463684) (.lf 38404811 44263842)) (.spT (.lf 36370882 36370882) (.lf 38329875 44151438)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_73_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36280381 36280381) (.lf 38255083 44001856)) (.spT (.lf 36192119 36192119) (.lf 38180439 43889890))) (.spC (.spT (.lf 36106039 36106039) (.lf 38106013 43796857)) (.spT (.lf 36022085 36022085) (.lf 38050194 43703825)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_73_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35940200 35940200) (.lf 37960072 43597315)) (.spT (.lf 35860334 35860334) (.lf 37904521 43486212))) (.spC (.spT (.lf 35782434 35782434) (.lf 37849078 43375362)) (.spT (.lf 35706453 35706453) (.lf 37775226 43283047)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_73_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35632342 35632342) (.lf 37719675 43190588)) (.spT (.lf 35560056 35560056) (.lf 37664448 43098543))) (.spC (.spT (.lf 35489551 35489551) (.lf 37591028 43006751)) (.spT (.lf 35420783 35420783) (.lf 37554318 42933331)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_73_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35353712 35353712) (.lf 37499536 42841585)) (.spT (.lf 35288297 35288297) (.lf 37462951 42768415))) (.spC (.spT (.lf 35224500 35224500) (.lf 37389870 42677104)) (.spT (.lf 35162282 35162282) (.lf 37353374 42604113)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_73_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35101609 35101609) (.lf 37298595 42531121)) (.spT (.lf 35042444 35042444) (.lf 37244012 42440149))) (.spC (.spT (.lf 34984754 34984754) (.lf 37207658 42367442)) (.spT (.lf 34928505 34928505) (.lf 37153181 42294806)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_73 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37533403 37533403) (.lf 39314525 45591094)) (.spT (.lf 37413690 37413690) (.lf 39237814 45437672))) (.spC (.spT (.lf 37297031 37297031) (.lf 39122934 45284585)) (.spT (.lf 37183336 37183336) (.lf 39046597 45170079)))) (.spC (.spC (.spT (.lf 37072521 37072521) (.lf 38932570 45018254)) (.spT (.lf 36964502 36964502) (.lf 38837613 44885314))) (.spC (.spT (.lf 36859200 36859200) (.lf 38743025 44752780)) (.spT (.lf 36756539 36756539) (.lf 38667429 44639386))))) (.spC (.spC (.spC (.spT (.lf 36656446 36656446) (.lf 38555123 44489384)) (.spT (.lf 36558851 36558851) (.lf 38498701 44376540))) (.spC (.spT (.lf 36463684 36463684) (.lf 38404811 44263842)) (.spT (.lf 36370882 36370882) (.lf 38329875 44151438)))) (.spC (.spC (.spT (.lf 36280381 36280381) (.lf 38255083 44001856)) (.spT (.lf 36192119 36192119) (.lf 38180439 43889890))) (.spC (.spT (.lf 36106039 36106039) (.lf 38106013 43796857)) (.spT (.lf 36022085 36022085) (.lf 38050194 43703825)))))) (.spC (.spC (.spC (.spC (.spT (.lf 35940200 35940200) (.lf 37960072 43597315)) (.spT (.lf 35860334 35860334) (.lf 37904521 43486212))) (.spC (.spT (.lf 35782434 35782434) (.lf 37849078 43375362)) (.spT (.lf 35706453 35706453) (.lf 37775226 43283047)))) (.spC (.spC (.spT (.lf 35632342 35632342) (.lf 37719675 43190588)) (.spT (.lf 35560056 35560056) (.lf 37664448 43098543))) (.spC (.spT (.lf 35489551 35489551) (.lf 37591028 43006751)) (.spT (.lf 35420783 35420783) (.lf 37554318 42933331))))) (.spC (.spC (.spC (.spT (.lf 35353712 35353712) (.lf 37499536 42841585)) (.spT (.lf 35288297 35288297) (.lf 37462951 42768415))) (.spC (.spT (.lf 35224500 35224500) (.lf 37389870 42677104)) (.spT (.lf 35162282 35162282) (.lf 37353374 42604113)))) (.spC (.spC (.spT (.lf 35101609 35101609) (.lf 37298595 42531121)) (.spT (.lf 35042444 35042444) (.lf 37244012 42440149))) (.spC (.spT (.lf 34984754 34984754) (.lf 37207658 42367442)) (.spT (.lf 34928505 34928505) (.lf 37153181 42294806))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B2b_sub_73_p0 c4_B2b_sub_73_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B2b_sub_73_p2 c4_B2b_sub_73_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B2b_sub_73_p4 c4_B2b_sub_73_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B2b_sub_73_p6 c4_B2b_sub_73_p7)))

private theorem c4_B2b_sub_74_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67152757 77435076) (.lf 77787809 89893279)) (.spT (.lf 66199880 76574241) (.lf 77032588 88911492))) (.spC (.spT (.lf 65494730 75737572) (.lf 76212050 87943408)) (.spT (.lf 64826417 74789782) (.lf 75434376 87165734)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_74_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64197869 74178377) (.lf 74702975 86434334)) (.spT (.lf 63573983 73571506) (.lf 73976999 85708357))) (.spC (.spT (.lf 62986589 73000131) (.lf 73293485 85024844)) (.spT (.lf 62516234 72546471) (.lf 72581206 84312565)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_74_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61875140 71920029) (.lf 72000163 83732555)) (.spT (.lf 61333958 71393606) (.lf 71370424 83102816))) (.spC (.spT (.lf 60915155 71021295) (.lf 70883089 82650552)) (.spT (.lf 60470519 70348413) (.lf 70365694 82167650)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_74_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60005055 69896155) (.lf 69824064 81624416)) (.spT (.lf 59654490 69488756) (.lf 69416134 81148497))) (.spC (.spT (.lf 59364397 69072643) (.lf 69078571 80675684)) (.spT (.lf 59132731 68646167) (.lf 68808996 80203928)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_74_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58877377 68249551) (.lf 68511857 79757402)) (.spT (.lf 58647836 67893762) (.lf 68244755 79356748))) (.spC (.spT (.lf 58475680 67593597) (.lf 68044428 79022935)) (.spT (.lf 58247705 67240236) (.lf 67779147 78625014)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_74_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58078598 66943666) (.lf 67582369 78295392)) (.spT (.lf 57908612 66614253) (.lf 67384567 77932755))) (.spC (.spT (.lf 57739012 66613727) (.lf 67187214 77636630)) (.spT (.lf 57626460 66340534) (.lf 67056245 77341949)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_74_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57458700 66078580) (.lf 66861033 77047968)) (.spT (.lf 57085919 65578396) (.lf 66730572 76787047))) (.spC (.spT (.lf 56974532 65339854) (.lf 66600366 76526635)) (.spT (.lf 56863362 65166754) (.lf 66470414 76331707)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_74_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56752407 64929266) (.lf 66340713 76072433)) (.spT (.lf 56438148 64745969) (.lf 66275991 75878265))) (.spC (.spT (.lf 56328079 64573891) (.lf 66146735 75684475)) (.spT (.lf 56273124 64391130) (.lf 66082201 75490875)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_74 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 67152757 77435076) (.lf 77787809 89893279)) (.spT (.lf 66199880 76574241) (.lf 77032588 88911492))) (.spC (.spT (.lf 65494730 75737572) (.lf 76212050 87943408)) (.spT (.lf 64826417 74789782) (.lf 75434376 87165734)))) (.spC (.spC (.spT (.lf 64197869 74178377) (.lf 74702975 86434334)) (.spT (.lf 63573983 73571506) (.lf 73976999 85708357))) (.spC (.spT (.lf 62986589 73000131) (.lf 73293485 85024844)) (.spT (.lf 62516234 72546471) (.lf 72581206 84312565))))) (.spC (.spC (.spC (.spT (.lf 61875140 71920029) (.lf 72000163 83732555)) (.spT (.lf 61333958 71393606) (.lf 71370424 83102816))) (.spC (.spT (.lf 60915155 71021295) (.lf 70883089 82650552)) (.spT (.lf 60470519 70348413) (.lf 70365694 82167650)))) (.spC (.spC (.spT (.lf 60005055 69896155) (.lf 69824064 81624416)) (.spT (.lf 59654490 69488756) (.lf 69416134 81148497))) (.spC (.spT (.lf 59364397 69072643) (.lf 69078571 80675684)) (.spT (.lf 59132731 68646167) (.lf 68808996 80203928)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58877377 68249551) (.lf 68511857 79757402)) (.spT (.lf 58647836 67893762) (.lf 68244755 79356748))) (.spC (.spT (.lf 58475680 67593597) (.lf 68044428 79022935)) (.spT (.lf 58247705 67240236) (.lf 67779147 78625014)))) (.spC (.spC (.spT (.lf 58078598 66943666) (.lf 67582369 78295392)) (.spT (.lf 57908612 66614253) (.lf 67384567 77932755))) (.spC (.spT (.lf 57739012 66613727) (.lf 67187214 77636630)) (.spT (.lf 57626460 66340534) (.lf 67056245 77341949))))) (.spC (.spC (.spC (.spT (.lf 57458700 66078580) (.lf 66861033 77047968)) (.spT (.lf 57085919 65578396) (.lf 66730572 76787047))) (.spC (.spT (.lf 56974532 65339854) (.lf 66600366 76526635)) (.spT (.lf 56863362 65166754) (.lf 66470414 76331707)))) (.spC (.spC (.spT (.lf 56752407 64929266) (.lf 66340713 76072433)) (.spT (.lf 56438148 64745969) (.lf 66275991 75878265))) (.spC (.spT (.lf 56328079 64573891) (.lf 66146735 75684475)) (.spT (.lf 56273124 64391130) (.lf 66082201 75490875))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B2b_sub_74_p0 c4_B2b_sub_74_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B2b_sub_74_p2 c4_B2b_sub_74_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B2b_sub_74_p4 c4_B2b_sub_74_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B2b_sub_74_p6 c4_B2b_sub_74_p7)))

private theorem c4_B2b_sub_75_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 119813243 139016823) (.lf 119813243 139016823)) (.lf 140698120 164298516)) (.spT (.spC (.lf 117839575 136701784) (.lf 117839575 136701784)) (.lf 138380419 161026467))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_75_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 115847635 134912434) (.lf 115847635 134912434)) (.lf 136041259 158294526)) (.spT (.spC (.lf 113583406 132304578) (.lf 113583406 132304578)) (.lf 133997014 156382167))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_75_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 112018439 130914974) (.lf 112018439 130914974)) (.lf 132150785 154660818)) (.spT (.spC (.lf 110281719 129234277) (.lf 110281719 129234277)) (.lf 130101935 152611968))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_75_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 108846982 127848286) (.lf 108846982 127848286)) (.lf 128409343 150921840)) (.spT (.spC (.lf 107788160 126823619) (.lf 107788160 126823619)) (.lf 161410173 161410173))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_75_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 107174046 125572784) (.lf 107174046 125572784)) (.lf 160197031 160197031)) (.spT (.spC (.lf 106547297 124473326) (.lf 106547297 124473326)) (.lf 159138111 159138111))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_75_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 106081799 123533267) (.lf 106081799 123533267)) (.lf 158216424 158216424)) (.spT (.spC (.lf 105719745 122694751) (.lf 105719745 122694751)) (.lf 157417448 157417448))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_75_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 105310973 121937187) (.lf 105310973 121937187)) (.lf 156728694 156728694)) (.spT (.spC (.lf 105003046 121154835) (.lf 105003046 121154835)) (.lf 156139366 156139366))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_75_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 104798161 120594236) (.lf 104798161 120594236)) (.lf 155640085 155640085)) (.spT (.spC (.lf 104593677 120034496) (.lf 104593677 120034496)) (.lf 155222664 155222664))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_75 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 119813243 139016823) (.lf 119813243 139016823)) (.lf 140698120 164298516)) (.spT (.spC (.lf 117839575 136701784) (.lf 117839575 136701784)) (.lf 138380419 161026467))) (.spC (.spT (.spC (.lf 115847635 134912434) (.lf 115847635 134912434)) (.lf 136041259 158294526)) (.spT (.spC (.lf 113583406 132304578) (.lf 113583406 132304578)) (.lf 133997014 156382167)))) (.spC (.spC (.spT (.spC (.lf 112018439 130914974) (.lf 112018439 130914974)) (.lf 132150785 154660818)) (.spT (.spC (.lf 110281719 129234277) (.lf 110281719 129234277)) (.lf 130101935 152611968))) (.spC (.spT (.spC (.lf 108846982 127848286) (.lf 108846982 127848286)) (.lf 128409343 150921840)) (.spT (.spC (.lf 107788160 126823619) (.lf 107788160 126823619)) (.lf 161410173 161410173))))) (.spC (.spC (.spC (.spT (.spC (.lf 107174046 125572784) (.lf 107174046 125572784)) (.lf 160197031 160197031)) (.spT (.spC (.lf 106547297 124473326) (.lf 106547297 124473326)) (.lf 159138111 159138111))) (.spC (.spT (.spC (.lf 106081799 123533267) (.lf 106081799 123533267)) (.lf 158216424 158216424)) (.spT (.spC (.lf 105719745 122694751) (.lf 105719745 122694751)) (.lf 157417448 157417448)))) (.spC (.spC (.spT (.spC (.lf 105310973 121937187) (.lf 105310973 121937187)) (.lf 156728694 156728694)) (.spT (.spC (.lf 105003046 121154835) (.lf 105003046 121154835)) (.lf 156139366 156139366))) (.spC (.spT (.spC (.lf 104798161 120594236) (.lf 104798161 120594236)) (.lf 155640085 155640085)) (.spT (.spC (.lf 104593677 120034496) (.lf 104593677 120034496)) (.lf 155222664 155222664)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B2b_sub_75_p0 c4_B2b_sub_75_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B2b_sub_75_p2 c4_B2b_sub_75_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B2b_sub_75_p4 c4_B2b_sub_75_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B2b_sub_75_p6 c4_B2b_sub_75_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37533403 37533403) (.lf 39314525 45591094)) (.spT (.lf 37413690 37413690) (.lf 39237814 45437672))) (.spC (.spT (.lf 37297031 37297031) (.lf 39122934 45284585)) (.spT (.lf 37183336 37183336) (.lf 39046597 45170079)))) (.spC (.spC (.spT (.lf 37072521 37072521) (.lf 38932570 45018254)) (.spT (.lf 36964502 36964502) (.lf 38837613 44885314))) (.spC (.spT (.lf 36859200 36859200) (.lf 38743025 44752780)) (.spT (.lf 36756539 36756539) (.lf 38667429 44639386))))) (.spC (.spC (.spC (.spT (.lf 36656446 36656446) (.lf 38555123 44489384)) (.spT (.lf 36558851 36558851) (.lf 38498701 44376540))) (.spC (.spT (.lf 36463684 36463684) (.lf 38404811 44263842)) (.spT (.lf 36370882 36370882) (.lf 38329875 44151438)))) (.spC (.spC (.spT (.lf 36280381 36280381) (.lf 38255083 44001856)) (.spT (.lf 36192119 36192119) (.lf 38180439 43889890))) (.spC (.spT (.lf 36106039 36106039) (.lf 38106013 43796857)) (.spT (.lf 36022085 36022085) (.lf 38050194 43703825)))))) (.spC (.spC (.spC (.spC (.spT (.lf 35940200 35940200) (.lf 37960072 43597315)) (.spT (.lf 35860334 35860334) (.lf 37904521 43486212))) (.spC (.spT (.lf 35782434 35782434) (.lf 37849078 43375362)) (.spT (.lf 35706453 35706453) (.lf 37775226 43283047)))) (.spC (.spC (.spT (.lf 35632342 35632342) (.lf 37719675 43190588)) (.spT (.lf 35560056 35560056) (.lf 37664448 43098543))) (.spC (.spT (.lf 35489551 35489551) (.lf 37591028 43006751)) (.spT (.lf 35420783 35420783) (.lf 37554318 42933331))))) (.spC (.spC (.spC (.spT (.lf 35353712 35353712) (.lf 37499536 42841585)) (.spT (.lf 35288297 35288297) (.lf 37462951 42768415))) (.spC (.spT (.lf 35224500 35224500) (.lf 37389870 42677104)) (.spT (.lf 35162282 35162282) (.lf 37353374 42604113)))) (.spC (.spC (.spT (.lf 35101609 35101609) (.lf 37298595 42531121)) (.spT (.lf 35042444 35042444) (.lf 37244012 42440149))) (.spC (.spT (.lf 34984754 34984754) (.lf 37207658 42367442)) (.spT (.lf 34928505 34928505) (.lf 37153181 42294806))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 67152757 77435076) (.lf 77787809 89893279)) (.spT (.lf 66199880 76574241) (.lf 77032588 88911492))) (.spC (.spT (.lf 65494730 75737572) (.lf 76212050 87943408)) (.spT (.lf 64826417 74789782) (.lf 75434376 87165734)))) (.spC (.spC (.spT (.lf 64197869 74178377) (.lf 74702975 86434334)) (.spT (.lf 63573983 73571506) (.lf 73976999 85708357))) (.spC (.spT (.lf 62986589 73000131) (.lf 73293485 85024844)) (.spT (.lf 62516234 72546471) (.lf 72581206 84312565))))) (.spC (.spC (.spC (.spT (.lf 61875140 71920029) (.lf 72000163 83732555)) (.spT (.lf 61333958 71393606) (.lf 71370424 83102816))) (.spC (.spT (.lf 60915155 71021295) (.lf 70883089 82650552)) (.spT (.lf 60470519 70348413) (.lf 70365694 82167650)))) (.spC (.spC (.spT (.lf 60005055 69896155) (.lf 69824064 81624416)) (.spT (.lf 59654490 69488756) (.lf 69416134 81148497))) (.spC (.spT (.lf 59364397 69072643) (.lf 69078571 80675684)) (.spT (.lf 59132731 68646167) (.lf 68808996 80203928)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58877377 68249551) (.lf 68511857 79757402)) (.spT (.lf 58647836 67893762) (.lf 68244755 79356748))) (.spC (.spT (.lf 58475680 67593597) (.lf 68044428 79022935)) (.spT (.lf 58247705 67240236) (.lf 67779147 78625014)))) (.spC (.spC (.spT (.lf 58078598 66943666) (.lf 67582369 78295392)) (.spT (.lf 57908612 66614253) (.lf 67384567 77932755))) (.spC (.spT (.lf 57739012 66613727) (.lf 67187214 77636630)) (.spT (.lf 57626460 66340534) (.lf 67056245 77341949))))) (.spC (.spC (.spC (.spT (.lf 57458700 66078580) (.lf 66861033 77047968)) (.spT (.lf 57085919 65578396) (.lf 66730572 76787047))) (.spC (.spT (.lf 56974532 65339854) (.lf 66600366 76526635)) (.spT (.lf 56863362 65166754) (.lf 66470414 76331707)))) (.spC (.spC (.spT (.lf 56752407 64929266) (.lf 66340713 76072433)) (.spT (.lf 56438148 64745969) (.lf 66275991 75878265))) (.spC (.spT (.lf 56328079 64573891) (.lf 66146735 75684475)) (.spT (.lf 56273124 64391130) (.lf 66082201 75490875))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 119813243 139016823) (.lf 119813243 139016823)) (.lf 140698120 164298516)) (.spT (.spC (.lf 117839575 136701784) (.lf 117839575 136701784)) (.lf 138380419 161026467))) (.spC (.spT (.spC (.lf 115847635 134912434) (.lf 115847635 134912434)) (.lf 136041259 158294526)) (.spT (.spC (.lf 113583406 132304578) (.lf 113583406 132304578)) (.lf 133997014 156382167)))) (.spC (.spC (.spT (.spC (.lf 112018439 130914974) (.lf 112018439 130914974)) (.lf 132150785 154660818)) (.spT (.spC (.lf 110281719 129234277) (.lf 110281719 129234277)) (.lf 130101935 152611968))) (.spC (.spT (.spC (.lf 108846982 127848286) (.lf 108846982 127848286)) (.lf 128409343 150921840)) (.spT (.spC (.lf 107788160 126823619) (.lf 107788160 126823619)) (.lf 161410173 161410173))))) (.spC (.spC (.spC (.spT (.spC (.lf 107174046 125572784) (.lf 107174046 125572784)) (.lf 160197031 160197031)) (.spT (.spC (.lf 106547297 124473326) (.lf 106547297 124473326)) (.lf 159138111 159138111))) (.spC (.spT (.spC (.lf 106081799 123533267) (.lf 106081799 123533267)) (.lf 158216424 158216424)) (.spT (.spC (.lf 105719745 122694751) (.lf 105719745 122694751)) (.lf 157417448 157417448)))) (.spC (.spC (.spT (.spC (.lf 105310973 121937187) (.lf 105310973 121937187)) (.lf 156728694 156728694)) (.spT (.spC (.lf 105003046 121154835) (.lf 105003046 121154835)) (.lf 156139366 156139366))) (.spC (.spT (.spC (.lf 104798161 120594236) (.lf 104798161 120594236)) (.lf 155640085 155640085)) (.spT (.spC (.lf 104593677 120034496) (.lf 104593677 120034496)) (.lf 155222664 155222664)))))) = true) :=
  ⟨c4_B2b_sub_73, c4_B2b_sub_74, c4_B2b_sub_75⟩
